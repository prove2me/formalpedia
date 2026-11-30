-- Prove2me | Theorems.hex_e8.hex_82.Thm_GlobalTheory_harmonic_punctured_eq_poissonInt
-- name    : GlobalTheory.harmonic_punctured_eq_poissonInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:16.837988+00:00
-- url     : https://prove2.me/theorems/e882c789-b526-4fb4-bf36-5da2d3698364
-- title:
--   Global Theory: harmonic punctured eq poisson Int
-- statement:
--   The Global Theory construction uses the harmonic punctured eq poisson Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPoissonPuncturedDisc.lean#L103-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPoissonPuncturedDisc.lean#L103-L197

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_4b.hex_73.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtA
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory
open Real InnerProductSpace ReciprocityTheory.AnForm.A

theorem GlobalTheory.harmonic_punctured_eq_poissonInt :
    ∀ (R : ℝ) (f : ℂ → ℝ), 0 < R → R ≤ 1 →
      InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 R \ {0}) →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ 0 →
        |f z| ≤ K - ε * Real.log ‖z‖) →
      ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ 0 → f w = ReciprocityTheory.AnForm.A.poissonInt f R w := by sorry
