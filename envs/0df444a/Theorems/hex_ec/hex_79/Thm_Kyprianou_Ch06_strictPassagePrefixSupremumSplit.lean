-- Prove2me | Theorems.hex_ec.hex_79.Thm_Kyprianou_Ch06_strictPassagePrefixSupremumSplit
-- name    : Kyprianou.Ch06.strictPassagePrefixSupremumSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:12:15.021393+00:00
-- url     : https://prove2.me/theorems/ec790eb4-acca-5345-b1e8-24d3a2e16256
-- title:
--   Pathwise strict entrance and supremum decomposition
-- statement:
--   On a right-continuous real path bounded above on each compact prefix, strict crossing before the horizon is equivalent to a strict prefix maximum outside the boundary case; at a finite first passage the prefix maximum splits into the passage value plus the shifted maximum.
-- source:
--   Kyprianou (2006), Exercise 6.7, pathwise decomposition at strict first passage.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictPassagePrefixSupremumSplit (f : NNReal → ℝ) (x : ℝ)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hb : ∀ t, BddAbove (f '' Icc 0 t)) :
    let tau : WithTop NNReal := sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ x < f u})
    (∀ t : NNReal, tau < (t : WithTop NNReal) → x < sSup (f '' Icc 0 t)) ∧
    (∀ t : NNReal, x < sSup (f '' Icc 0 t) → tau ≤ (t : WithTop NNReal)) ∧
    ∀ (s t : NNReal), tau = (s : WithTop NNReal) → s ≤ t →
      x ≤ f s ∧ sSup (f '' Icc 0 t) =
        f s + sSup ((fun u => f (s+u) - f s) '' Icc 0 (t-s)) := by
  sorry
end Kyprianou.Ch06
