-- Prove2me | Theorems.hex_e0.hex_fd.Thm_UpperTheory_Esk_CuspRegionVolume_measurableSet_cusp_region
-- name    : UpperTheory.Esk.CuspRegionVolume.measurableSet_cusp_region
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:20.865999+00:00
-- url     : https://prove2.me/theorems/e0fd5e5f-2400-4219-b3d2-972cc85d3ee3
-- title:
--   Cusp Region Volume: measurable Set cusp region
-- statement:
--   The Cusp Region Volume construction uses the measurable Set cusp region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CuspRegionVolumeFiniteProof.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CuspRegionVolumeFiniteProof.lean#L14-L19

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_de.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CuspRegionVolumeFiniteProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CuspRegionVolume
open UpperTheory.Esk

theorem UpperTheory.Esk.CuspRegionVolume.measurableSet_cusp_region (C c : ℝ) : MeasurableSet (B1 C c) := by sorry
