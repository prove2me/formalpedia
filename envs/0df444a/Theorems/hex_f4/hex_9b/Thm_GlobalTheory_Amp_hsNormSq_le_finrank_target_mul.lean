-- Prove2me | Theorems.hex_f4.hex_9b.Thm_GlobalTheory_Amp_hsNormSq_le_finrank_target_mul
-- name    : GlobalTheory.Amp.hsNormSq_le_finrank_target_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:19.739407+00:00
-- url     : https://prove2.me/theorems/f49b50bc-bbac-524c-8058-911701639230
-- title:
--   Amp: hs Norm Sq le finrank target mul
-- statement:
--   The Amp construction uses the hs Norm Sq le finrank target mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeHsNormLeDegreeBoundRealPlace.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeHsNormLeDegreeBoundRealPlace.lean#L19-L45

import Mathlib
import Definitions.hex_27.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeDegenerateOperatorNormLeRealPlaceStatement
import Definitions.hex_cb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOneSideOfGoodLocalDataStatement
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeHsNormLeDegreeBoundRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp

theorem GlobalTheory.Amp.hsNormSq_le_finrank_target_mul {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (J : Wq →L[ℂ] Wp) : hsNormSq J ≤ Module.finrank ℂ Wp * ‖J‖ ^ 2 := by sorry
