-- Prove2me | Theorems.hex_e9.hex_72.Thm_P2M_PositivityTheory_SiegelWeilFormula_HeightDict_vol_image_mulVec__ad26a7de61f8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_HeightDict_vol_image_mulVec__ad26a7de61f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:09.313759+00:00
-- url     : https://prove2.me/theorems/e972e982-8bf6-55f4-a2c8-778f3828a609
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Height Dict vol image mul Vec  ad26a7de61f8: P2 M Positivity Theory Siegel Weil Formula Height Dict vol image mul Vec  ad26a7de61f8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Height Dict vol image mul Vec  ad26a7de61f8 construction uses the P2 M Positivity Theory Siegel Weil Formula Height Dict vol image mul Vec  ad26a7de61f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/VolImageMulVec.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/VolImageMulVec.lean#L94-L100

import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_HeightDict_vol_image_mulVec__ad26a7de61f8 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (μ : Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    [μ.IsAddHaarMeasure] (M : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) (hM : IsUnit M.det)
    (L : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) :
    μ ((fun y => M *ᵥ y) '' L) = ((‖Algebra.norm (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) M.det‖₊ : ℝ≥0) : ℝ≥0∞) * μ L := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«HeightDict».«vol_image_mulVec'» := P2M_PositivityTheory_SiegelWeilFormula_HeightDict_vol_image_mulVec__ad26a7de61f8
