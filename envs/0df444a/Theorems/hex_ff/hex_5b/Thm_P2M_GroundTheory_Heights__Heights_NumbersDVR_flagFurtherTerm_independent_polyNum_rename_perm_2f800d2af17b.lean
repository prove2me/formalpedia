-- Prove2me | Theorems.hex_ff.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_polyNum_rename_perm_2f800d2af17b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_polyNum_rename_perm_2f800d2af17b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:28.377835+00:00
-- url     : https://prove2.me/theorems/ff5b1b94-dc0d-55f4-8932-d971248a430b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent poly Num rename perm 2f800d2af17b: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent poly Num
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent poly Num rename perm 2f800d2af17b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent poly Num rename perm 2f800d2af17b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L220-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L220-L248

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_polyNum_rename_perm_2f800d2af17b {F : Type*} [Field F] {K : Type} [Fintype K] {κ : K → Type} [∀ k, Fintype (κ k)]
    (I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily F κ) (W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver F κ)) (n : ℕ)
    {m r : ℕ} (deg : Fin r → K → ℤ) (e : Fin m → Fin r) (he : Function.Injective e)
    (hsym : ∀ (L : Fin n → K → ℤ) (σ : Equiv.Perm (Fin n)), I W n (L ∘ σ) = I W n L)
    (P : MvPolynomial (Fin m) ℤ) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n deg (rename e P) =
      IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n (deg ∘ e) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«polyNum_rename_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_polyNum_rename_perm_2f800d2af17b
