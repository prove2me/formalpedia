-- Prove2me | Theorems.hex_e8.hex_51.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splitEquiv
-- name    : PI.UnitaryGroupMassFormula.MeasWCore.splitEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:24.126085+00:00
-- url     : https://prove2.me/theorems/e851ca32-8af3-5cf1-8aa8-e88179dfdc96
-- title:
--   Meas WCore: split Equiv
-- statement:
--   The Meas WCore construction uses the split Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L171-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L171-L193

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
variable {σ J}

theorem PI.UnitaryGroupMassFormula.MeasWCore.splitEquiv (K₁ : Subgroup (HA (Ainf F) σ J)) (K₂ : Subgroup (HA (Af F) σ J))
    (K : Subgroup (HA (AF F) σ J)) (hinj : Function.Injective (splitA σ J))
    (hc1 : Continuous (haMap σ J (fstA F))) (hc2 : Continuous (haMap σ J (sndA F)))
    (hmem : ∀ g, g ∈ K ↔ haMap σ J (fstA F) g ∈ K₁ ∧ haMap σ J (sndA F) g ∈ K₂) :
    ∃ e : (K₁ × K₂) ≃ₜ* K,
      ∀ p, splitA σ J (e p : HA (AF F) σ J) = ((p.1 : HA (Ainf F) σ J), (p.2 : HA (Af F) σ J)) := by sorry
