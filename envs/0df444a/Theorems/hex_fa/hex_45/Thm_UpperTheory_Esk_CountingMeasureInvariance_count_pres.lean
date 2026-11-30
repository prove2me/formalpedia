-- Prove2me | Theorems.hex_fa.hex_45.Thm_UpperTheory_Esk_CountingMeasureInvariance_count_pres
-- name    : UpperTheory.Esk.CountingMeasureInvariance.count_pres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:17.646933+00:00
-- url     : https://prove2.me/theorems/fa454b22-de13-4076-b0fc-104acf6bfea7
-- title:
--   Counting Measure Invariance: count pres
-- statement:
--   The Counting Measure Invariance construction uses the count pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L20-L29

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_9d.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CountingMeasureInvarianceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CountingMeasureInvariance
variable {G Ω X : Type} [Group G] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable Ω]
  [MeasurableSpace X] [MulAction G Ω] [MulAction G X]
omit [Countable Ω]

theorem UpperTheory.Esk.CountingMeasureInvariance.count_pres (g : G) :
    MeasurePreserving (fun ω : Ω => g • ω) Measure.count Measure.count := by sorry
