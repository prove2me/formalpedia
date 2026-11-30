-- Prove2me | Theorems.hex_e2.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:29.068904+00:00
-- url     : https://prove2.me/theorems/e2e65a83-3070-4493-b3c6-3d39adfc5884
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul eq sum a93b0937b855: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul eq sum a93b0937b855
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul eq sum a93b0937b855 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul eq sum a93b0937b855 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L133-L143

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (e : ℕ)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855 {N r : ℕ} (d : Fin N → K → ℤ) (Y : Fin r → K → ℤ)
    (A : MvPolynomial (Fin N) ℤ) (R : MvPolynomial (Fin r) ℤ) :
    polyNum I V e (Fin.append d Y) (rename (Fin.castAdd r) A * rename (Fin.natAdd N) R) =
      ∑ ν ∈ R.support, R.coeff ν *
        polyNum I V e (Fin.append d Y) (rename (Fin.castAdd r) A * rename (Fin.natAdd N) (monomial ν 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«polyNum_mul_eq_sum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855
