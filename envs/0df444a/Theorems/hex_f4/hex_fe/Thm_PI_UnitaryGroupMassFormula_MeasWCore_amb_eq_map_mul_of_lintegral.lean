-- Prove2me | Theorems.hex_f4.hex_fe.Thm_PI_UnitaryGroupMassFormula_MeasWCore_amb_eq_map_mul_of_lintegral
-- name    : PI.UnitaryGroupMassFormula.MeasWCore.amb_eq_map_mul_of_lintegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:35:08.665704+00:00
-- url     : https://prove2.me/theorems/f4fe3cca-c955-5e73-ab30-43c172cb9123
-- title:
--   Meas WCore: amb eq map mul of lintegral
-- statement:
--   The Meas WCore construction uses the amb eq map mul of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ProductDecompositionHolds.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ProductDecompositionHolds.lean#L11-L34

import Mathlib
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_60.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ProductDecompositionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField

theorem PI.UnitaryGroupMassFormula.MeasWCore.amb_eq_map_mul_of_lintegral {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul₂ G] {K N H : Subgroup G} (μK : Measure K) (μN : Measure N) (μH : Measure H)
    [SFinite μN] [SFinite μH]
    (h : ∀ f : G → ENNReal, Measurable f →
      ∫⁻ k, f (k : G) ∂μK = ∫⁻ m, ∫⁻ x, f ((m : G) * (x : G)) ∂μH ∂μN) :
    amb μK = ((amb μN).prod (amb μH)).map (fun p => p.1 * p.2) := by sorry
