-- Prove2me | Theorems.hex_20.hex_39.Thm_Nonadditivity_MaskDerivative_mean_convex
-- name    : Nonadditivity.MaskDerivative.mean_convex
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:02.262622+00:00
-- url     : https://prove2.me/theorems/203950e9-c626-56e9-81f9-4bf6bbf2dea7
-- title:
--   A supermodular mask deficit has a convex Bernoulli average
-- statement:
--   A supermodular mask deficit has a convex Bernoulli average. The diagonal
--   second differences vanish because writing the same coordinate twice is idempotent.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskDerivative.lean#L70-L90

import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
open Nonadditivity
open Nonadditivity.MaskDerivative
open Finset


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem Nonadditivity.MaskDerivative.mean_convex (f : (I → Bool) → ℝ)
    (h : ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b) :
    ConvexOn ℝ (Set.Icc 0 1) (mean f) := by sorry
