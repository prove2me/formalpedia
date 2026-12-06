-- Prove2me | Theorems.hex_dc.hex_4a.Thm_GlobalTheory_CompanionTheory_NullFr_scale_image
-- name    : GlobalTheory.CompanionTheory.NullFr.scale_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:27.140132+00:00
-- url     : https://prove2.me/theorems/dc4a74e4-1816-54dd-84a6-d65029c0531a
-- title:
--   Null Fr: scale image
-- statement:
--   The Null Fr construction uses the scale image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullSingOfIdemEx.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullSingOfIdemEx.lean#L19-L28

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_f6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingMultiplicative
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureUnitImage
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureComplementImageEqZero
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate
import Definitions.hex_a7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PieceMeasureLtTop
import Definitions.hex_e9.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDependentColumn
import Definitions.hex_9d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GUEqOneAdd
import Definitions.hex_fd.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlGD
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Definitions.hex_d6.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFrameLeftInvGram
import Definitions.hex_f0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullSingOfIdemEx
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr

theorem GlobalTheory.CompanionTheory.NullFr.scale_image {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) (φ : Z ≃ₜ Z) (s : ℝ≥0)
    (h : ν.map φ = s • ν) (B : Set Z) : (s : ℝ≥0∞) * ν (φ '' B) = ν B := by sorry
