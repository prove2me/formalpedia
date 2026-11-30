-- Prove2me | Theorems.hex_ff.hex_3e.Thm_GlobalTheory_HolSecAlg_exists_sec_of_same_ex
-- name    : GlobalTheory.HolSecAlg.exists_sec_of_same_ex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:20:23.623652+00:00
-- url     : https://prove2.me/theorems/ff3e56f5-b5cf-5b8c-b3b3-1fa07361a09a
-- title:
--   Hol Sec Alg: exists sec of same ex
-- statement:
--   The Hol Sec Alg construction uses the exists sec of same ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAlgebraicSectionOfHolomorphicTheta.lean#L208-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAlgebraicSectionOfHolomorphicTheta.lean#L208-L308

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}

theorem GlobalTheory.HolSecAlg.exists_sec_of_same_ex (hL : Out.Laws) (P : Out.PolAV (Sp ℂ)) (N : LB P.A.left) (hN : N.IsLB)
    (u₀ : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u₀.Λ → ℂ) (hAH : u₀.IsAH Hm χ)
    (hsec : ∀ n θ, u₀.IsThetaFn Hm χ n θ → ∃ s, u₀.IsFnPow n s θ)
    (u : HolUnif P.A N P.g) (hu : u.ex = u₀.ex) (ϑ : (Fin P.g → ℂ) → ℂ) (hϑ : Differentiable ℂ ϑ)
    (hper : ∀ (l : u₀.Λ) i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ N.U i → ϑ (z + l) * u.fr i (z + l) = ϑ z * u.fr i z) :
    ∃ s : N.Sec, u.IsFn s ϑ := by sorry
