-- Prove2me | Theorems.hex_1a.hex_81.Thm_Nonadditivity_MaskChains_nested_cost
-- name    : Nonadditivity.MaskChains.nested_cost
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:37.506915+00:00
-- url     : https://prove2.me/theorems/1a816dff-2555-5448-9716-1a74e47b66c4
-- title:
--   Nested cost (Mask Chains)
-- statement:
--   If adding one coordinate increases a set function by between zero and $C$, its increase between nested sets is bounded by $C$ times the number of added coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskChains.lean#L10-L27

import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Telescope a finite cost over the additional coordinates of two masks. -/


variable {I : Type*} [DecidableEq I]
open Finset

theorem Nonadditivity.MaskChains.nested_cost (f : Finset I → ℝ) (C : ℝ) (step : ∀ (a : Finset I) i, i ∉ a →
    0 ≤ f (insert i a)-f a ∧ f (insert i a)-f a ≤ C)
    (s t : Finset I) (sub : s ⊆ t) :
    0 ≤ f t - f s ∧ f t - f s ≤ ((t.card-s.card : ℕ):ℝ)*C := by sorry
