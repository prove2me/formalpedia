-- Prove2me | Theorems.hex_f2.hex_17.Thm_GlobalTheory_GaussPairing_contDiffOn_gaussMoment
-- name    : GlobalTheory.GaussPairing.contDiffOn_gaussMoment
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:32.995681+00:00
-- url     : https://prove2.me/theorems/f21785d3-4121-5e8a-a1df-d585a732c670
-- title:
--   Gauss Pairing: cont Diff On gauss Moment
-- statement:
--   The Gauss Pairing construction uses the cont Diff On gauss Moment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L166-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L166-L181

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem GlobalTheory.GaussPairing.contDiffOn_gaussMoment (n : ℕ) :
    ∀ ys : List (V →L[ℝ] V →L[ℝ] ℂ), ContDiffOn ℝ n (gaussMoment μ ys) negDef := by sorry
