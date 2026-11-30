-- Prove2me | Theorems.hex_e8.hex_03.Thm_GlobalTheory_GaussMean_Density_gaussDens_spec
-- name    : GlobalTheory.GaussMean.Density.gaussDens_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:45:35.602273+00:00
-- url     : https://prove2.me/theorems/e803a7f7-57d9-5e0d-ae35-b4d154dfb659
-- title:
--   Density: gauss Dens spec
-- statement:
--   The Density construction uses the gauss Dens spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L207-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L207-L219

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

theorem GlobalTheory.GaussMean.Density.gaussDens_spec (n : ℕ) (ε : Fin n → Bool) :
    (∀ β : ℝ, β ≠ 0 → HasDerivAt (fun t : ℝ => ∫ y in {y : Fin n → ℂ | qEps ε y ≤ t}, gauss y) (gaussDens ε β) β ∧
      0 ≤ gaussDens ε β) ∧ ContinuousOn (gaussDens ε) {β | β ≠ 0} ∧
      ∀ s : Bool, (∃ a, ε a = s) → 0 < gaussDens ε (sgn ℝ s) := by sorry
