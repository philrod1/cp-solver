//! Element: `result` is the entry of an array that the index variables
//! select. The array has one dimension, with entries that are variables or
//! integers, or two, with integer entries. Index values select entries
//! through offsets: in one dimension, `index = p + offset` selects position
//! p, and every index value must select some position.

use std::sync::{Arc, Mutex};

use super::{Constraint, PropagationContext, Propagator};
use crate::domain::Conflict;
use crate::engine::Engine;
use crate::lit::Lit;
use crate::model::VarId;
use crate::proof::{Ineq, Justification, Line, NotEncodable, OpbEncoder, PbLit, Pol, Reason};
use crate::store::Event;

/// An entry of an [`Element`] array.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Var(VarId),
    Val(i64),
}

impl From<VarId> for Entry {
    fn from(x: VarId) -> Self {
        Entry::Var(x)
    }
}

impl From<i64> for Entry {
    fn from(v: i64) -> Self {
        Entry::Val(v)
    }
}

/// One index of the array: the variable, the value that selects position
/// 0, and how many positions there are.
#[derive(Copy, Clone, Debug)]
struct Dim {
    var: VarId,
    offset: i64,
    len: usize,
}

impl Dim {
    /// The index value that selects position `p`.
    fn value(&self, p: usize) -> i64 {
        self.offset + p as i64
    }
}

/// The constraint's name, once its encoding is written, for the proof steps
/// that cite its rows: shared by the constraint and the propagator. `None`
/// when no proof is being written.
type Bridge = Arc<Mutex<Option<String>>>;

#[derive(Clone, Debug)]
pub struct Element {
    dims: Vec<Dim>,
    /// Row-major: the last dimension varies fastest.
    entries: Vec<Entry>,
    result: VarId,
    bridge: Bridge,
}

impl Element {
    /// `result = entries[index]`, with `index` from 0. Change where it
    /// starts with [`Element::offset`].
    pub fn new(entries: &[Entry], index: VarId, result: VarId) -> Self {
        let dim = Dim {
            var: index,
            offset: 0,
            len: entries.len(),
        };
        Self {
            dims: vec![dim],
            entries: entries.to_vec(),
            result,
            bridge: Bridge::default(),
        }
    }

    /// Index value `offset` selects the first entry.
    pub fn offset(mut self, offset: i64) -> Self {
        for dim in &mut self.dims {
            dim.offset = offset;
        }
        self
    }

    /// `result = rows[i − oᵢ][j − oⱼ]`, for `(i, oᵢ)` and `(j, oⱼ)`.
    ///
    /// # Panics
    /// If the rows have different lengths.
    pub fn matrix(
        rows: &[Vec<i64>],
        (i, oi): (VarId, i64),
        (j, oj): (VarId, i64),
        result: VarId,
    ) -> Self {
        let width = rows.first().map_or(0, Vec::len);
        assert!(
            rows.iter().all(|row| row.len() == width),
            "the rows of an element matrix must have the same length"
        );
        let dims = vec![
            Dim {
                var: i,
                offset: oi,
                len: rows.len(),
            },
            Dim {
                var: j,
                offset: oj,
                len: width,
            },
        ];
        Self {
            dims,
            entries: rows.iter().flatten().map(|&v| Entry::Val(v)).collect(),
            result,
            bridge: Bridge::default(),
        }
    }

    /// The position in each dimension of the entry at `flat`.
    fn coords(&self, mut flat: usize) -> Vec<usize> {
        let mut coords = vec![0; self.dims.len()];
        for (d, dim) in self.dims.iter().enumerate().rev() {
            coords[d] = flat % dim.len;
            flat /= dim.len;
        }
        coords
    }
}

impl Constraint for Element {
    fn post(&self, engine: &mut Engine) {
        engine.add(Box::new(Prop(self.clone())));
    }

    /// As CakePB-CP writes it. For each entry whose index values all lie
    /// in their declared domains, two rows that say `result` is the entry
    /// when those values are chosen:
    ///
    /// ```text
    /// @c[name][{p}ge]   index = p + offset ⇒ entry − result ≥ 0
    /// @c[name][{p}le]   index = p + offset ⇒ result − entry ≥ 0
    /// ```
    ///
    /// In two dimensions the role is `{i}_{j}ge`, and both `eq` atoms
    /// guard the row. For each index whose declared domain goes beyond the
    /// positions, a row for each end it passes:
    ///
    /// ```text
    /// @c[name][lb]      index ≥ offset
    /// @c[name][ub]      index ≤ offset + len − 1
    /// ```
    ///
    /// numbered by dimension from 1 in two dimensions (`1lb`, `2ub`).
    fn encode(&self, opb: &mut OpbEncoder<'_>) -> Result<(), NotEncodable> {
        let numbered = self.dims.len() > 1;
        for (d, dim) in self.dims.iter().enumerate() {
            let prefix = if numbered {
                (d + 1).to_string()
            } else {
                String::new()
            };
            let (lo, hi) = opb.declared(dim.var);
            let index = opb.linear(&[(1, dim.var)]);
            let last = dim.value(dim.len) - 1;
            if lo < dim.offset {
                opb.row(
                    &format!("{prefix}lb"),
                    &Ineq::ge(index.clone(), dim.offset.into()),
                );
            }
            if hi > last {
                opb.row(&format!("{prefix}ub"), &Ineq::le(index, last.into()));
            }
        }
        for (flat, &entry) in self.entries.iter().enumerate() {
            let coords = self.coords(flat);
            let chosen: Vec<(VarId, i64)> = self
                .dims
                .iter()
                .zip(&coords)
                .map(|(dim, &p)| (dim.var, dim.value(p)))
                .collect();
            let declared = |(x, v): &(VarId, i64)| {
                let (lo, hi) = opb.declared(*x);
                (lo..=hi).contains(v)
            };
            if !chosen.iter().all(declared) {
                continue;
            }
            let guards: Vec<PbLit> = chosen.iter().map(|&(x, v)| opb.eq(x, v)).collect();
            // entry − result as terms and a constant
            let (entry, constant) = match entry {
                Entry::Var(x) => (opb.linear(&[(1, x)]), 0),
                Entry::Val(c) => (Vec::new(), i128::from(c)),
            };
            let result = opb.linear(&[(1, self.result)]);
            let negated =
                |terms: &[(i128, PbLit)]| terms.iter().map(|&(c, l)| (-c, l)).collect::<Vec<_>>();
            let ge = Ineq::ge([entry.clone(), negated(&result)].concat(), -constant);
            let le = Ineq::ge([result, negated(&entry)].concat(), constant);
            let role: Vec<String> = coords.iter().map(usize::to_string).collect();
            let role = role.join("_");
            for (suffix, row) in [("ge", ge), ("le", le)] {
                let row = guards.iter().fold(row, |row, &g| row.implied_by(g));
                opb.row(&format!("{role}{suffix}"), &row);
            }
        }
        *self.bridge.lock().unwrap() = Some(opb.constraint_name().to_string());
        Ok(())
    }
}

/// The propagator follows GCS's, in four rules; see [`Prop::propagate`].
/// Every value it leaves takes part in some solution of the constraint,
/// unless a variable appears in more than one role.
struct Prop(Element);

impl Propagator for Prop {
    fn name(&self) -> &'static str {
        "element"
    }

    fn watches(&self) -> Vec<(VarId, Event)> {
        let el = &self.0;
        let entries = el.entries.iter().filter_map(|&e| match e {
            Entry::Var(x) => Some(x),
            Entry::Val(_) => None,
        });
        el.dims
            .iter()
            .map(|d| d.var)
            .chain(entries)
            .chain([el.result])
            .map(|x| (x, Event::Domain))
            .collect()
    }

    /// In order, each reading the domains the rules before it left:
    ///
    /// 0. every index selects a position;
    /// 1. an index value goes if no entry it can select can equal `result`;
    /// 2. a value of `result` goes if no entry the indices can still select
    ///    can take it;
    /// 3. once every index is fixed, the selected entry takes only values
    ///    `result` can.
    fn propagate(&mut self, ctx: &mut PropagationContext<'_>) -> Result<(), Conflict> {
        self.in_range(ctx)?;
        self.index_support(ctx)?;
        self.result_support(ctx)?;
        self.fixed_index(ctx)
    }
}

impl Prop {
    fn index_vars(&self) -> Vec<VarId> {
        self.0.dims.iter().map(|d| d.var).collect()
    }

    /// The entries the indices can still select: their flat positions and
    /// coordinates.
    fn live(&self, ctx: &PropagationContext<'_>) -> Vec<(usize, Vec<usize>)> {
        let el = &self.0;
        (0..el.entries.len())
            .map(|flat| (flat, el.coords(flat)))
            .filter(|(_, coords)| {
                el.dims
                    .iter()
                    .zip(coords)
                    .all(|(dim, &p)| ctx.domain(dim.var).contains(dim.value(p)))
            })
            .collect()
    }

    /// Whether `entry` can take the value `v`.
    fn can_be(ctx: &PropagationContext<'_>, entry: Entry, v: i64) -> bool {
        match entry {
            Entry::Var(x) => ctx.domain(x).contains(v),
            Entry::Val(c) => c == v,
        }
    }

    /// Whether `entry` and `result` share a value.
    fn meets(&self, ctx: &PropagationContext<'_>, entry: Entry) -> bool {
        let result = ctx.domain(self.0.result);
        match entry {
            Entry::Var(x) => ctx.domain(x).iter().any(|v| result.contains(v)),
            Entry::Val(c) => result.contains(c),
        }
    }

    /// Rule 0: index values outside the positions go, by RUP from the
    /// encoding's `lb` and `ub` rows.
    fn in_range(&self, ctx: &mut PropagationContext<'_>) -> Result<(), Conflict> {
        let why = Justification::Rup(Reason::Lits(&[]));
        for dim in &self.0.dims {
            ctx.set_lower(dim.var, dim.offset, why)?;
            ctx.set_upper(dim.var, dim.value(dim.len) - 1, why)?;
        }
        Ok(())
    }

    /// Rule 1: an index value goes if none of the entries it selects, with
    /// the other indices as they are, shares a value with `result`.
    ///
    /// The proof assumes the value, splits on the other indices' values,
    /// and refutes each entry that leaves: a constant by RUP, as the rows
    /// then fix `result` to it; a variable value by value, over the smaller
    /// of its domain and `result`'s, as the rows make them equal.
    fn index_support(&self, ctx: &mut PropagationContext<'_>) -> Result<(), Conflict> {
        let el = &self.0;
        let live = self.live(ctx);
        for (d, dim) in el.dims.iter().enumerate() {
            let values: Vec<i64> = ctx.domain(dim.var).iter().collect();
            for v in values {
                let p = (v - dim.offset) as usize;
                let selected: Vec<Entry> = live
                    .iter()
                    .filter(|(_, coords)| coords[d] == p)
                    .map(|&(flat, _)| el.entries[flat])
                    .collect();
                if selected.iter().any(|&e| self.meets(ctx, e)) {
                    continue;
                }
                let mut vars = vec![el.result];
                vars.extend(self.index_vars().into_iter().filter(|&x| x != dim.var));
                vars.extend(selected.iter().filter_map(|&e| match e {
                    Entry::Var(x) => Some(x),
                    Entry::Val(_) => None,
                }));
                let reason = ctx.reason_lits(Reason::Domains(&vars));
                let mut helpers = Vec::new();
                if ctx.is_logging() {
                    let mut assumed = [reason.as_slice(), &[Lit::Eq(dim.var, v)]].concat();
                    let mut chosen = vec![0; el.dims.len()];
                    chosen[d] = v;
                    let others: Vec<usize> = (0..el.dims.len()).filter(|&e| e != d).collect();
                    let leaf = |ctx: &mut PropagationContext<'_>, assumed: &[Lit], flat: usize| {
                        self.unequal(ctx, assumed, el.entries[flat])
                    };
                    self.refute(ctx, &mut assumed, &mut chosen, &others, &mut helpers, &leaf);
                }
                let result = ctx.remove(dim.var, v, Justification::Rup(Reason::Lits(&reason)));
                ctx.proof.delete(&helpers);
                result?;
            }
        }
        Ok(())
    }

    /// Lines from which "`assumed` ⇒ `entry` ≠ `result`" follows by RUP,
    /// where `assumed` selects `entry` and includes the domains of both.
    fn unequal(
        &self,
        ctx: &mut PropagationContext<'_>,
        assumed: &[Lit],
        entry: Entry,
    ) -> Vec<Line> {
        let Entry::Var(x) = entry else {
            return Vec::new();
        };
        let r = self.0.result;
        let smaller = if ctx.domain(x).size() <= ctx.domain(r).size() {
            x
        } else {
            r
        };
        let values: Vec<i64> = ctx.domain(smaller).iter().collect();
        values
            .into_iter()
            .filter_map(|w| ctx.rup(&[assumed, &[Lit::Eq(smaller, w)]].concat(), &[]))
            .collect()
    }

    /// Log lines from which "`assumed` ⇒ ⊥" follows by RUP, splitting on
    /// the current values of the indices in `split`. For each value, the
    /// split goes on to the next index, then logs "`assumed` ∧ index = value
    /// ⇒ ⊥", so the values cascade through the index's atoms. Once every
    /// index has a value in `chosen`, `leaf` logs what refutes the entry
    /// they select, given by its flat position.
    fn refute(
        &self,
        ctx: &mut PropagationContext<'_>,
        assumed: &mut Vec<Lit>,
        chosen: &mut [i64],
        split: &[usize],
        helpers: &mut Vec<Line>,
        leaf: &Leaf<'_>,
    ) {
        let Some((&d, rest)) = split.split_first() else {
            let flat = self
                .0
                .dims
                .iter()
                .zip(chosen.iter())
                .fold(0, |flat, (dim, &v)| {
                    flat * dim.len + (v - dim.offset) as usize
                });
            helpers.extend(leaf(ctx, assumed, flat));
            return;
        };
        let var = self.0.dims[d].var;
        let values: Vec<i64> = ctx.domain(var).iter().collect();
        for v in values {
            chosen[d] = v;
            assumed.push(Lit::Eq(var, v));
            self.refute(ctx, assumed, chosen, rest, helpers, leaf);
            helpers.extend(ctx.rup(assumed, &[]));
            assumed.pop();
        }
    }

    /// Rule 2: a value of `result` goes if none of the entries the indices
    /// can still select can take it.
    ///
    /// The proof assumes the value and splits on every index. Each entry
    /// that leaves is refuted by RUP: the rows fix it to the value, which
    /// the reason excludes.
    fn result_support(&self, ctx: &mut PropagationContext<'_>) -> Result<(), Conflict> {
        let el = &self.0;
        let live = self.live(ctx);
        let values: Vec<i64> = ctx.domain(el.result).iter().collect();
        for r in values {
            if live
                .iter()
                .any(|&(flat, _)| Self::can_be(ctx, el.entries[flat], r))
            {
                continue;
            }
            let mut reason = ctx.reason_lits(Reason::Domains(&self.index_vars()));
            reason.extend(live.iter().filter_map(|&(flat, _)| match el.entries[flat] {
                Entry::Var(x) => Some(excludes(ctx, x, r)),
                Entry::Val(_) => None,
            }));
            let mut helpers = Vec::new();
            if ctx.is_logging() {
                let mut assumed = [reason.as_slice(), &[Lit::Eq(el.result, r)]].concat();
                let mut chosen = vec![0; el.dims.len()];
                let all: Vec<usize> = (0..el.dims.len()).collect();
                let leaf = |_: &mut PropagationContext<'_>, _: &[Lit], _: usize| Vec::new();
                self.refute(ctx, &mut assumed, &mut chosen, &all, &mut helpers, &leaf);
            }
            let result = ctx.remove(el.result, r, Justification::Rup(Reason::Lits(&reason)));
            ctx.proof.delete(&helpers);
            result?;
        }
        Ok(())
    }

    /// Rule 3: once every index is fixed, the entry they select loses the
    /// values `result` can't take. (`result` losing the values the entry
    /// can't take is rule 2.)
    ///
    /// A value is one RUP step: the rows make the entry equal to `result`.
    /// A bound is a `pol` first, of the entry's row with `result`'s bound,
    /// as `MinMax` does it, so it costs one line however far it moves.
    fn fixed_index(&self, ctx: &mut PropagationContext<'_>) -> Result<(), Conflict> {
        let el = &self.0;
        let Some(flat) = el.dims.iter().try_fold(0, |flat, dim| {
            let p = (ctx.fixed_value(dim.var)? - dim.offset) as usize;
            Some(flat * dim.len + p)
        }) else {
            return Ok(());
        };
        let Entry::Var(x) = el.entries[flat] else {
            return Ok(());
        };
        let fixed: Vec<Lit> = el
            .dims
            .iter()
            .map(|dim| Lit::Eq(dim.var, ctx.domain(dim.var).lower()))
            .collect();
        let name = el
            .bridge
            .lock()
            .unwrap()
            .clone()
            .filter(|_| ctx.is_logging());
        let row = |suffix: &str| {
            let role: Vec<String> = el.coords(flat).iter().map(usize::to_string).collect();
            name.as_ref()
                .map(|name| Line::row(name, &format!("{}{suffix}", role.join("_"))))
        };
        let r = el.result;
        let (lo, hi) = (ctx.domain(r).lower(), ctx.domain(r).upper());
        if ctx.domain(x).lower() < lo {
            // entry − result ≥ 0, plus result ≥ lo
            let helper = row("ge").map(|row| {
                let half = ctx.proof.ge_atom(r, lo).flag.implies;
                ctx.proof.pol(Pol::default().add(&row, 1).add(&half, 1))
            });
            let reason = [fixed.as_slice(), &[Lit::Ge(r, lo)]].concat();
            let result = ctx.set_lower(x, lo, Justification::Rup(Reason::Lits(&reason)));
            ctx.proof.delete(helper.as_slice());
            result?;
        }
        if ctx.domain(x).upper() > hi {
            // result − entry ≥ 0, plus result ≤ hi
            let helper = row("le").map(|row| {
                let half = ctx.proof.ge_atom(r, hi + 1).flag.implied_by;
                ctx.proof.pol(Pol::default().add(&row, 1).add(&half, 1))
            });
            let reason = [fixed.as_slice(), &[Lit::Lt(r, hi + 1)]].concat();
            let result = ctx.set_upper(x, hi, Justification::Rup(Reason::Lits(&reason)));
            ctx.proof.delete(helper.as_slice());
            result?;
        }
        let missing: Vec<i64> = ctx
            .domain(x)
            .iter()
            .filter(|&v| !ctx.domain(r).contains(v))
            .collect();
        for v in missing {
            let reason = [fixed.as_slice(), &[excludes(ctx, r, v)]].concat();
            ctx.remove(x, v, Justification::Rup(Reason::Lits(&reason)))?;
        }
        Ok(())
    }
}

/// What [`Prop::refute`] logs for one entry: given what is assumed and the
/// entry's flat position, lines from which "assumed ⇒ ⊥" follows by RUP.
type Leaf<'a> = dyn Fn(&mut PropagationContext<'_>, &[Lit], usize) -> Vec<Line> + 'a;

/// A literal, true now, that says `x` isn't `v`: a bound if `v` is beyond
/// one, so the literal doesn't name a value outside the domain.
fn excludes(ctx: &PropagationContext<'_>, x: VarId, v: i64) -> Lit {
    let d = ctx.domain(x);
    if v < d.lower() {
        Lit::Ge(x, d.lower())
    } else if v > d.upper() {
        Lit::Lt(x, d.upper() + 1)
    } else {
        Lit::Neq(x, v)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::ops::ControlFlow;

    use proptest::prelude::*;

    use super::*;
    use crate::constraints::testing::{propagate, values};
    use crate::proof::{Encoding, write_opb};
    use crate::{Config, Model, enumerate};

    /// The rows the constraint writes, without the variables' own.
    fn rows(m: &Model) -> Vec<String> {
        let opb = write_opb(m, &mut Encoding::new(m), None).unwrap();
        opb.lines()
            .filter(|l| l.starts_with("@c["))
            .map(String::from)
            .collect()
    }

    #[test]
    fn one_pair_of_rows_per_entry_as_cakepb_writes_them() {
        // element (A B C) (I 0) R, as in GCS's element_sat.scp
        let mut m = Model::new();
        let [a, b, c] = ["A", "B", "C"].map(|n| m.int_var_named(n, 0, 1));
        let i = m.int_var_named("I", 0, 2);
        let r = m.int_var_named("R", 0, 1);
        m.post(Element::new(&[a.into(), b.into(), c.into()], i, r));
        assert_eq!(
            rows(&m),
            [
                "@c[_1][0ge] 1 i[A][b0] -1 i[R][b0] 1 ~i[I][eq0] >= 0 ;",
                "@c[_1][0le] 1 i[R][b0] -1 i[A][b0] 1 ~i[I][eq0] >= 0 ;",
                "@c[_1][1ge] 1 i[B][b0] -1 i[R][b0] 1 ~i[I][eq1] >= 0 ;",
                "@c[_1][1le] 1 i[R][b0] -1 i[B][b0] 1 ~i[I][eq1] >= 0 ;",
                "@c[_1][2ge] 1 i[C][b0] -1 i[R][b0] 1 ~i[I][eq2] >= 0 ;",
                "@c[_1][2le] 1 i[R][b0] -1 i[C][b0] 1 ~i[I][eq2] >= 0 ;",
            ]
        );
    }

    #[test]
    fn index_values_outside_the_array_go() {
        // element (A B) (I 1) R: only I = 1 and I = 2 select an entry.
        let mut m = Model::new();
        let (a, b) = (m.int_var(-3, 5), m.int_var(2, 7));
        let (i, r) = (m.int_var(-1, 4), m.int_var(-2, 9));
        m.post(Element::new(&[a.into(), b.into()], i, r).offset(1));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, i), BTreeSet::from([1, 2]));
    }

    #[test]
    fn an_empty_array_selects_nothing() {
        let mut m = Model::new();
        let (i, r) = (m.int_var(0, 2), m.int_var(0, 2));
        m.post(Element::new(&[], i, r));
        assert!(propagate(&m).1.is_err());
    }

    #[test]
    fn an_index_whose_entry_cant_meet_the_result_goes() {
        // B can't equal R, so I = 0; then A and R share their values.
        let mut m = Model::new();
        let (a, b) = (m.int_var(0, 1), m.int_var(5, 6));
        let (i, r) = (m.int_var(0, 1), m.int_var(0, 2));
        m.post(Element::new(&[a.into(), b.into()], i, r));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, i), BTreeSet::from([0]));
        assert_eq!(values(&store, r), BTreeSet::from([0, 1]));
        assert_eq!(values(&store, b), BTreeSet::from([5, 6]));
    }

    #[test]
    fn the_result_takes_only_values_some_entry_can() {
        // element (1 9 2) (I 0) R with R in 0..=5: 9 is out of reach, so
        // I ≠ 1, and R is 1 or 2.
        let mut m = Model::new();
        let (i, r) = (m.int_var(0, 2), m.int_var(0, 5));
        m.post(Element::new(&[1.into(), 9.into(), 2.into()], i, r));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, i), BTreeSet::from([0, 2]));
        assert_eq!(values(&store, r), BTreeSet::from([1, 2]));
    }

    #[test]
    fn a_fixed_index_ties_its_entry_to_the_result() {
        // I = 1: B = R, and A is free.
        let mut m = Model::new();
        let (a, b) = (m.int_var(0, 9), m.int_var(0, 9));
        let (i, r) = (m.int_var(1, 1), m.int_var(3, 5));
        m.post(Element::new(&[a.into(), b.into()], i, r));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, b), BTreeSet::from([3, 4, 5]));
        assert_eq!(values(&store, a).len(), 10);
    }

    #[test]
    fn matrices_like_gcs_cases() {
        let small = vec![vec![1, 2], vec![3, 4]];
        let mut m = Model::new();
        let (i, j, r) = (m.int_var(0, 1), m.int_var(0, 1), m.int_var(0, 9));
        m.post(Element::matrix(&small, (i, 0), (j, 0), r));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, r), BTreeSet::from([1, 2, 3, 4]));

        let mut m = Model::new();
        let (i, j, r) = (m.int_var(0, 1), m.int_var(0, 1), m.int_var(5, 9));
        m.post(Element::matrix(&small, (i, 0), (j, 0), r));
        assert!(propagate(&m).1.is_err());

        // Row 0 is out of I's reach.
        let big = vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 9]];
        let mut m = Model::new();
        let (i, j, r) = (m.int_var(1, 2), m.int_var(0, 1), m.int_var(0, 9));
        m.post(Element::matrix(&big, (i, 0), (j, 0), r));
        let (store, result) = propagate(&m);
        assert!(result.is_ok());
        assert_eq!(values(&store, r), BTreeSet::from([4, 5, 7, 8]));
    }

    /// Every assignment to variables with these domains that `ok` accepts.
    fn brute_force(domains: &[(i64, i64)], ok: &dyn Fn(&[i64]) -> bool) -> Vec<Vec<i64>> {
        let mut found = Vec::new();
        let mut values: Vec<i64> = domains.iter().map(|&(lo, _)| lo).collect();
        if domains.iter().any(|&(lo, hi)| lo > hi) {
            return found;
        }
        loop {
            if ok(&values) {
                found.push(values.clone());
            }
            let Some(k) = (0..domains.len()).rev().find(|&k| values[k] < domains[k].1) else {
                return found;
            };
            values[k] += 1;
            for later in k + 1..domains.len() {
                values[later] = domains[later].0;
            }
        }
    }

    /// The model's variables, in order, with these domains.
    fn vars(m: &mut Model, domains: &[(i64, i64)]) -> Vec<VarId> {
        domains.iter().map(|&(lo, hi)| m.int_var(lo, hi)).collect()
    }

    /// Search finds exactly `expected`, and if `consistent`, at the root
    /// every value left takes part in one of them.
    fn agrees(
        m: &Model,
        all: &[VarId],
        expected: &[Vec<i64>],
        consistent: bool,
    ) -> Result<(), TestCaseError> {
        let mut found = Vec::new();
        enumerate(m, &Config::default(), |sol| {
            found.push(all.iter().map(|&v| sol.value(v)).collect::<Vec<i64>>());
            ControlFlow::Continue(())
        })
        .unwrap();
        found.sort();
        prop_assert_eq!(&found, expected);
        let (store, outcome) = propagate(m);
        prop_assert_eq!(outcome.is_err(), expected.is_empty());
        if outcome.is_ok() && consistent {
            for (k, &x) in all.iter().enumerate() {
                for value in values(&store, x) {
                    prop_assert!(
                        expected.iter().any(|s| s[k] == value),
                        "{} of variable {}",
                        value,
                        k
                    );
                }
            }
        }
        Ok(())
    }

    /// An entry for a random array: an integer, a variable with this
    /// domain, or the index or result itself.
    #[derive(Copy, Clone, Debug)]
    enum Pick {
        Val(i64),
        Var((i64, i64)),
        Index,
        Result,
    }

    fn domain() -> impl Strategy<Value = (i64, i64)> {
        (-2i64..=2, 0i64..=3).prop_map(|(lo, w)| (lo, lo + w))
    }

    proptest! {
        #[test]
        fn one_dimension(
            entries in prop::collection::vec(prop_oneof![
                3 => (-2i64..=2).prop_map(Pick::Val),
                3 => domain().prop_map(Pick::Var),
                1 => Just(Pick::Index),
                1 => Just(Pick::Result),
            ], 0..=4),
            index in (-2i64..=2, 0i64..=5).prop_map(|(lo, w)| (lo, lo + w)),
            offset in -1i64..=1,
            result in domain(),
        ) {
            // Variables: the index, result, then the variable entries.
            let mut domains = vec![index, result];
            let mut slots = Vec::new(); // where each entry's value is
            for e in &entries {
                slots.push(match *e {
                    Pick::Val(_) => None,
                    Pick::Var(d) => {
                        domains.push(d);
                        Some(domains.len() - 1)
                    }
                    Pick::Index => Some(0),
                    Pick::Result => Some(1),
                });
            }
            let mut m = Model::new();
            let all = vars(&mut m, &domains);
            let array: Vec<Entry> = entries
                .iter()
                .zip(&slots)
                .map(|(e, slot)| match (e, slot) {
                    (&Pick::Val(c), _) => Entry::Val(c),
                    (_, &Some(k)) => Entry::Var(all[k]),
                    _ => unreachable!(),
                })
                .collect();
            m.post(Element::new(&array, all[0], all[1]).offset(offset));
            let expected = brute_force(&domains, &|v| {
                let p = v[0] - offset;
                if p < 0 || p as usize >= entries.len() {
                    return false;
                }
                let entry = match (entries[p as usize], slots[p as usize]) {
                    (Pick::Val(c), _) => c,
                    (_, Some(k)) => v[k],
                    _ => unreachable!(),
                };
                entry == v[1]
            });
            let aliased = entries.iter().any(|e| matches!(e, Pick::Index | Pick::Result));
            agrees(&m, &all, &expected, !aliased)?;
        }

        #[test]
        fn two_dimensions(
            rows in (0usize..=3, 0usize..=3).prop_flat_map(|(h, w)| {
                prop::collection::vec(prop::collection::vec(-2i64..=2, w), h)
            }),
            i in (-1i64..=1, 0i64..=3).prop_map(|(lo, w)| (lo, lo + w)),
            j in (-1i64..=1, 0i64..=3).prop_map(|(lo, w)| (lo, lo + w)),
            (oi, oj) in (-1i64..=1, -1i64..=1),
            result in domain(),
        ) {
            let domains = [i, j, result];
            let mut m = Model::new();
            let all = vars(&mut m, &domains);
            m.post(Element::matrix(&rows, (all[0], oi), (all[1], oj), all[2]));
            let expected = brute_force(&domains, &|v| {
                let (p, q) = (v[0] - oi, v[1] - oj);
                let width = rows.first().map_or(0, Vec::len) as i64;
                (0..rows.len() as i64).contains(&p)
                    && (0..width).contains(&q)
                    && rows[p as usize][q as usize] == v[2]
            });
            agrees(&m, &all, &expected, true)?;
        }
    }
}
