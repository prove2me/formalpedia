-- Prove2me | Theorems.hex_e4.hex_f6.Thm_GlobalTheory_GaussMean_Density_measurableSet_qEps
-- name    : GlobalTheory.GaussMean.Density.measurableSet_qEps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:40:53.819062+00:00
-- url     : https://prove2.me/theorems/e4f638f7-7777-5848-aa5c-74d28385835a
-- title:
--   Density: measurable Set q Eps
-- statement:
--   The Density construction uses the measurable Set q Eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L126-L128

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density

theorem GlobalTheory.GaussMean.Density.measurableSet_qEps {n : ℕ} (ε : Fin n → Bool) (t : ℝ) :
    MeasurableSet {y : Fin n → ℂ | qEps ε y ≤ t} := by sorry
