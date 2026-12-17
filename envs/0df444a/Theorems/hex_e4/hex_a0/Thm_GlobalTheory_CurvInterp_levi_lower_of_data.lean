-- Prove2me | Theorems.hex_e4.hex_a0.Thm_GlobalTheory_CurvInterp_levi_lower_of_data
-- name    : GlobalTheory.CurvInterp.levi_lower_of_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:33:36.486129+00:00
-- url     : https://prove2.me/theorems/e4a00841-a619-541b-ac0b-631b9277e267
-- title:
--   Curv Interp: levi lower of data
-- statement:
--   The Curv Interp construction uses the levi lower of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPlurisubharmonicCorrection.lean#L55-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPlurisubharmonicCorrection.lean#L55-L96

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHoldsStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSncStatement
import Definitions.hex_a4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExistStatement
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlagStatement
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdaptedStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesChartEstimateStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open Filter Topology
open scoped ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram

theorem GlobalTheory.CurvInterp.levi_lower_of_data {e : ℕ} {T : Type} [Fintype T] {p q : T → ℕ} {U : Set (Fin e → ℂ)} (hU : IsOpen U)
    {H₀W HW : ∀ τ, (Fin e → ℂ) → Matrix (Fin (p τ)) (Fin (p τ)) ℂ}
    {H₀ω Hω : ∀ τ, (Fin e → ℂ) → Matrix (Fin (q τ)) (Fin (q τ)) ℂ} {r : (Fin e → ℂ) → ℝ}
    {G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ} {Cμ C₀ C₂ C₃ CP κ : ℝ} {χ : ℝ → ℝ} (hκ : 2 * Cμ + 2 < κ)
    (hχ : IsCutoff χ) (hW : ∀ τ, IsData Cμ C₀ C₂ C₃ CP U (H₀W τ) (HW τ) r G)
    (hω : ∀ τ, IsData Cμ C₀ C₂ C₃ CP U (H₀ω τ) (Hω τ) r G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ lam : ∀ τ, Fin (p τ + q τ) → ℝ,
      (∀ τ, Antitone fun i => lam τ (Fin.castAdd (q τ) i)) → (∀ τ, Antitone fun i => lam τ (Fin.natAdd (p τ) i)) →
      ∀ z ∈ U, ∀ w, -(C * ∑ τ, ∑ i, |lam τ i|) * (form (G z) w w).re ≤
        levi (fun v => -(1 / 2) * Real.log (pairWeightNormSq
          (fun τ => interp (H₀W τ) (HW τ) fun x => 1 * cutWeight χ κ R r x)
          (fun τ => interp (H₀ω τ) (Hω τ) fun x => 1 * cutWeight χ κ R r x) id (fun _ _ => 1) (fun _ _ => 1) lam v)) z w := by sorry
