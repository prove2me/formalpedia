-- Prove2me | Theorems.hex_e8.hex_72.Thm_MetricCodes_Spherical_HigherHierarchy_Entropy_phase_relativeEntropy_eq_base_add_phase
-- name    : MetricCodes.Spherical.HigherHierarchy.Entropy.phase_relativeEntropy_eq_base_add_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:33.730806+00:00
-- url     : https://prove2.me/theorems/e8721a4b-8c29-411b-8106-8395335bd54c
-- title:
--   MetricCodes.Spherical.HigherHierarchy.Entropy.phase_relativeEntropy_eq_base_add_phase
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
open MetricCodes.Spherical.HigherHierarchy MetricCodes.Spherical.HigherHierarchy.Entropy

theorem MetricCodes.Spherical.HigherHierarchy.Entropy.phase_relativeEntropy_eq_base_add_phase {K : ℝ → ℝ}
    (hac : comparisonMeasure ≪ arcsineMeasure)
    (hphase : Integrable K comparisonMeasure)
    (htilt : Integrable (fun t => Real.exp (-K t)) arcsineMeasure)
    (hllr : Integrable (llr comparisonMeasure arcsineMeasure) comparisonMeasure) :
    (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal =
      (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal +
        (∫ t, K t ∂comparisonMeasure) + Real.log (phaseNormalizer K) := by sorry
