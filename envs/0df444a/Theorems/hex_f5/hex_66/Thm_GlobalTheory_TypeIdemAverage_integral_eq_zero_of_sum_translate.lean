-- Prove2me | Theorems.hex_f5.hex_66.Thm_GlobalTheory_TypeIdemAverage_integral_eq_zero_of_sum_translate
-- name    : GlobalTheory.TypeIdemAverage.integral_eq_zero_of_sum_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:08:44.084755+00:00
-- url     : https://prove2.me/theorems/f5664fdf-d3d9-5498-bfb2-21be91458c87
-- title:
--   Type Idem Average: integral eq zero of sum translate
-- statement:
--   The Type Idem Average construction uses the integral eq zero of sum translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralCompactOpenTypeIdempotentUnipotentEqZero.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralCompactOpenTypeIdempotentUnipotentEqZero.lean#L12-L21

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompactOpenTypeIdempotentUnipotentEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
noncomputable section
open GlobalTheory GlobalTheory.TypeIdemAverage

theorem GlobalTheory.TypeIdemAverage.integral_eq_zero_of_sum_translate {N ι : Type} [Group N] [MeasurableSpace N] [MeasurableMul N]
    (ν : Measure N) [ν.IsMulLeftInvariant] [Fintype ι] [Nonempty ι] (n : ι → N) (F : N → ℂ)
    (h : ∀ u, ∑ i, F (n i * u) = 0) : ∫ u, F u ∂ν = 0 := by sorry
