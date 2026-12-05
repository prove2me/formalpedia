-- Prove2me | Theorems.hex_b0.hex_93.Thm_Nonadditivity_SMFiniteContact_wide_secants
-- name    : Nonadditivity.SMFiniteContact.wide_secants
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:40.716724+00:00
-- url     : https://prove2.me/theorems/b0932d61-3f47-5e58-9690-e5af35cf16c5
-- title:
--   The two finite secants from the contact bound, for any admissible step and any
-- statement:
--   The two finite secants from the contact bound, for any admissible step and any
--   finite deficit, including zero. Both estimates use the same function and tangent.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWideContact.lean#L75-L106

import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite entropy secants for the narrower density interval of the revised manuscript. -/

open Nonadditivity
open Contact MaskDerivative PhysicalSprinkling

theorem Nonadditivity.SMFiniteContact.wide_secants (h : ℝ → ℝ) {l rate ceiling η θ : ℝ}
    (hl : l ∈ Set.Icc (1/2) 0.5001) (hη : 0 < η) (hη' : η ≤ 0.05)
    (hθ : 0 < θ) (hr : l+2*θ ≤ 0.55)
    (cv : ConvexOn ℝ (Set.Icc 0 1) h) (hd : DifferentiableAt ℝ h l)
    (contact : ∀ v ∈ Set.Icc (0.45:ℝ) 0.55,
      h v ≤ ceiling+(v-l)*rate+binaryKL v l/Real.log 2) :
    let δ := ceiling-h l
    rate-2.92*η-δ/η ≤ deriv h l ∧
      h (l+2*θ)-h (l+θ) ≤ θ*rate+11.68*θ^2+δ+θ*(2.92*η+δ/η) := by sorry
