-- Prove2me | Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
-- name    : MeasureTheory.StronglyAdapted.isStronglyProgressive_of_rightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:49:12.659145+00:00
-- url     : https://prove2.me/theorems/fcdc7ed1-3685-49e7-9020-0b6340602f02
-- title:
--   Measure Theory Strongly Adapted: is Strongly Progressive of right Continuous
-- statement:
--   The source theorem `MeasureTheory.StronglyAdapted.isStronglyProgressive_of_rightContinuous` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L21-L196

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.Probability.Process.Adapted



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}

theorem MeasureTheory.StronglyAdapted.isStronglyProgressive_of_rightContinuous {𝓕 : Filtration ι mΩ}
    (h : StronglyAdapted 𝓕 X) (hu_cont : ∀ ω, IsRightContinuous (X · ω)) :
    IsStronglyProgressive 𝓕 X := by sorry
