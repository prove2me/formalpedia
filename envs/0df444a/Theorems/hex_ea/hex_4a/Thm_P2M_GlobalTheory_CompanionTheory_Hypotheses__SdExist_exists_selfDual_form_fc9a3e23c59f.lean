-- Prove2me | Theorems.hex_ea.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_selfDual_form_fc9a3e23c59f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_selfDual_form_fc9a3e23c59f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:28.564494+00:00
-- url     : https://prove2.me/theorems/ea4a7128-6823-5959-afe3-f710a2947704
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists self Dual form fc9a3e23c59f: P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists self Dual form fc9a3e23c59f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists self Dual form fc9a3e23c59f construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist exists self Dual form fc9a3e23c59f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L248-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L248-L292

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_54.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualAdelicMeasures
import Definitions.hex_91.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAuto
import Definitions.hex_d8.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquiv
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SdExist
open MeasureTheory Topology
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_selfDual_form_fc9a3e23c59f (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (hψ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF K ψ) (B : Matrix ι ι K) (hB : B.IsSymm) (hd : B.det ≠ 0)
    {W : Type} [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [MeasurableSpace W]
    [BorelSpace W] (e : W ≃ₜ+ (ι → AdeleRing (𝓞 K) K)) :
    ∃ μ : Measure W, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual μ (fun X Y =>
      ψ (dotProduct (e X) (Matrix.mulVec (B.map (algebraMap K (AdeleRing (𝓞 K) K))) (e Y)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExist».«exists_selfDual_form» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_exists_selfDual_form_fc9a3e23c59f
