-- Prove2me | Theorems.hex_fb.hex_a8.Thm_GlobalTheory_JSW_MirCinf_continuousOn_toGLInf
-- name    : GlobalTheory.JSW.MirCinf.continuousOn_toGLInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:57.780169+00:00
-- url     : https://prove2.me/theorems/fba88480-56f2-5a0b-938f-40c544b05c5d
-- title:
--   Mir Cinf: continuous On to GLInf
-- statement:
--   The Mir Cinf construction uses the continuous On to GLInf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovArchimedeanTotallyComplexMirabolic.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovArchimedeanTotallyComplexMirabolic.lean#L38-L41

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_15.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharacters
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCompactPartitionOnCompact
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSectionStatement
import Definitions.hex_dd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslateStatement
import Definitions.hex_33.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSumStatement
import Definitions.hex_88.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnipotentTimesGLrSetClosedSubgroupStatement
import Definitions.hex_e0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement
import Definitions.hex_bd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReductionStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegrStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement
import Definitions.hex_df.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovArchimedeanTotallyComplexMirabolic
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_continuousOn_toGLInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.continuousOn_toGLInf :
    ContinuousOn (fun x : Fin n → Fin n → Cinf E => toGLInf (Matrix.of x)) {x | IsUnit (Matrix.of x)} := by sorry
