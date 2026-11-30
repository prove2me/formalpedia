-- Prove2me | Theorems.hex_ec.hex_61.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_haPair
-- name    : PI.UnitaryGroupMassFormula.MeasWCore.continuous_haPair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:04:50.477469+00:00
-- url     : https://prove2.me/theorems/ec611d56-dd5e-4995-b4de-95c7786a7063
-- title:
--   Meas WCore: continuous ha Pair
-- statement:
--   The Meas WCore construction uses the continuous ha Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L143-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L143-L167

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)

theorem PI.UnitaryGroupMassFormula.MeasWCore.continuous_haPair :
    Continuous (fun p : HA (Ainf F) σ J × HA (Af F) σ J => haPair σ J p.1 p.2) := by sorry
