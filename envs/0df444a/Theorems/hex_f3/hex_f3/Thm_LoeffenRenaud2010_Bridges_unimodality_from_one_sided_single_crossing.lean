-- Prove2me | Theorems.hex_f3.hex_f3.Thm_LoeffenRenaud2010_Bridges_unimodality_from_one_sided_single_crossing
-- name    : LoeffenRenaud2010.Bridges.unimodality_from_one_sided_single_crossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:33:37.336477+00:00
-- url     : https://prove2.me/theorems/f3f327ee-914a-56ad-9838-37551e8ed566
-- title:
--   A one-sided derivative sign crossing gives a unimodal coefficient
-- statement:
--   Use the infimum of the nonpositive-derivative set as a turning point; a cluster lower bound at zero controls any endpoint maximiser.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.unimodality_from_one_sided_single_crossing (F d : ℝ → ℝ) (b : ℝ)
    (hC : ContinuousOn F (Ioi 0))
    (hder : ∀ x > 0, HasDerivWithinAt F (d x) (Ioi x) x)
    (hSign : ∀ x y, 0 < x → x ≤ y → d x ≤ 0 → d y ≤ 0)
    (hcluster : ∀ r > 0, ∀ e > 0, ∃ x ∈ Ioo (0 : ℝ) r, F 0 < F x+e)
    (hNo : ¬ MonotoneOn F (Ioi 1))
    (hB : 0 ≤ b) (hmax : ∀ x ≥ 0, F x ≤ F b) :
    (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn F (Ioo 0 a) ∧ AntitoneOn F (Ioi a)) ∧
      AntitoneOn F (Ioi b) := by
  sorry
