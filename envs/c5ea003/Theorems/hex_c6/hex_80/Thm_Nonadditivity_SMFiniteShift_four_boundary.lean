-- Prove2me | Theorems.hex_c6.hex_80.Thm_Nonadditivity_SMFiniteShift_four_boundary
-- name    : Nonadditivity.SMFiniteShift.four_boundary
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:41.127855+00:00
-- url     : https://prove2.me/theorems/c6801f1f-a221-51f3-995e-aa5209ac3c34
-- title:
--   Zeroth and first derivatives of a finite four-factor product
-- statement:
--   Zeroth and first derivatives of a finite four-factor product.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftStrip.lean#L15-L53

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a2.hex_1d.Def_CapacityGap_SMFiniteShiftStrip
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A trace derivative at the left edge of a four-factor analytic strip. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Finset
open scoped Matrix

variable {d I : Type*} [Fintype d] [Fintype I]
local notation "Mat" => Matrix d d ℂ

theorem Nonadditivity.SMFiniteShift.four_boundary (X₁ X₂ X₃ X₄ : I → Mat) (s₁ s₂ s₃ s₄ : I → ℝ)
    {gain : ℝ} (pos : 0 < gain)
    (normalized : ((∑ i,X₁ i)*(∑ i,X₂ i)*(∑ i,X₃ i)*(∑ i,X₄ i)).trace=1)
    (left : ∀ z : ℂ, z.re=0 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ 1)
    (right : ∀ z : ℂ, z.re=1 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ gain) :
    let Y := fun (X : I → Mat) => ∑ i, X i
    let T := fun (X : I → Mat) (s : I → ℝ) => ∑ i, (s i:ℂ) • X i
    (T X₁ s₁*Y X₂*Y X₃*Y X₄ + Y X₁*T X₂ s₂*Y X₃*Y X₄ +
        Y X₁*Y X₂*T X₃ s₃*Y X₄ + Y X₁*Y X₂*Y X₃*T X₄ s₄).trace.re ≤ Real.log gain := by sorry
