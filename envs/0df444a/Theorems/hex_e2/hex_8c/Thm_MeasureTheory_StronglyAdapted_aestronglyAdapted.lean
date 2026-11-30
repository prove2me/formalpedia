-- Prove2me | Theorems.hex_e2.hex_8c.Thm_MeasureTheory_StronglyAdapted_aestronglyAdapted
-- name    : MeasureTheory.StronglyAdapted.aestronglyAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:49:12.140877+00:00
-- url     : https://prove2.me/theorems/e28cebb0-759f-591b-8385-f4356af76290
-- title:
--   Measure Theory Strongly Adapted: aestrongly Adapted
-- statement:
--   The source theorem `MeasureTheory.StronglyAdapted.aestronglyAdapted` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L212-L214

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem MeasureTheory.StronglyAdapted.aestronglyAdapted (hX : StronglyAdapted 𝓕 X) :
    AEStronglyAdapted X 𝓕 P := by sorry
