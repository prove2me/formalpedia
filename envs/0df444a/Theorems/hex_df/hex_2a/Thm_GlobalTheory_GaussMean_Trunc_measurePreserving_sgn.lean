-- Prove2me | Theorems.hex_df.hex_2a.Thm_GlobalTheory_GaussMean_Trunc_measurePreserving_sgn
-- name    : GlobalTheory.GaussMean.Trunc.measurePreserving_sgn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:49:59.287874+00:00
-- url     : https://prove2.me/theorems/df2a4ad4-1ce3-59f4-8a56-3d820b6c3aae
-- title:
--   Trunc: measure Preserving sgn
-- statement:
--   The Trunc construction uses the measure Preserving sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L26-L31

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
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
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density

theorem GlobalTheory.GaussMean.Trunc.measurePreserving_sgn (s : Bool) (c : ℝ) :
    MeasurePreserving (fun t : ℝ => sgn ℝ s * (t - c)) volume volume := by sorry
