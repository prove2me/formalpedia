-- Prove2me | Theorems.hex_9c.hex_3e.Thm_Nonadditivity_SMFiniteContact_wide_bernoulli_quadratic
-- name    : Nonadditivity.SMFiniteContact.wide_bernoulli_quadratic
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:25.684003+00:00
-- url     : https://prove2.me/theorems/9c3e0d9d-9908-56f4-b4e3-d7ceb1871c74
-- title:
--   On the contact interval the curvature of binary relative entropy in bits is
-- statement:
--   On the contact interval the curvature of binary relative entropy in bits is
--   at most 5.84. Subtracting it from the quadratic leaves a convex function with
--   a horizontal tangent at the reference density.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWideContact.lean#L8-L73

import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite entropy secants for the narrower density interval of the revised manuscript. -/

open Nonadditivity
open Contact MaskDerivative PhysicalSprinkling

theorem Nonadditivity.SMFiniteContact.wide_bernoulli_quadratic {v l : ℝ} (hv : v ∈ Set.Icc 0.45 0.55)
    (hl : l ∈ Set.Icc 0.45 0.55) :
    binaryKL v l / Real.log 2 ≤ 2.92*(v-l)^2 := by sorry
