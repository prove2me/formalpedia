-- Prove2me | Theorems.hex_9b.hex_7c.Thm_Nonadditivity_SMPhysicalSecants_wide_mask_secants
-- name    : Nonadditivity.SMPhysicalSecants.wide_mask_secants
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:52:18.689704+00:00
-- url     : https://prove2.me/theorems/9b7c74bc-e47f-5846-a7e2-1a7f1c5a17af
-- title:
--   Wide mask secants (SMPhysical Secants)
-- statement:
--   If the mask entropy deficit is sufficiently close to its purity bound, its derivative and the specified finite increment satisfy quantitative one-sided bounds.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWidePhysicalSecants.lean#L11-L69

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! Finite slope and enlargement estimates under near-saturation, for the
physical mask channel and its actual input, with the same step in both tests. -/

open Nonadditivity
open Entropy Contact MaskDerivative PhysicalSprinkling Finset DeterministicCatalogue

theorem Nonadditivity.SMPhysicalSecants.wide_mask_secants {p N : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε θ : ℝ} (big : 336 ≤ Q.L) (hθ : 0 < θ) (hθ' : Q.l+2*θ ≤ 0.55)
    (radial : (∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W v).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let h := fun v => mean (deficit P ρ) v / ((N:ℝ)*Real.log 2)
    let W := Real.logb 2 ((p:ℝ)/Q.root)
    let x := ((10^6*Q.L)^4)⁻¹
    let s := sharpShortfall p
    let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
    δ ≤ s → W-2*x ≤ deriv h Q.l ∧
      h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+s+2*θ*x := by sorry
