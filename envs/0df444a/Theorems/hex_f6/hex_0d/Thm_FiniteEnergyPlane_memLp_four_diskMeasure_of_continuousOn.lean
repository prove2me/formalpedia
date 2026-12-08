-- Prove2me | Theorems.hex_f6.hex_0d.Thm_FiniteEnergyPlane_memLp_four_diskMeasure_of_continuousOn
-- name    : FiniteEnergyPlane.memLp_four_diskMeasure_of_continuousOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:47:35.454649+00:00
-- url     : https://prove2.me/theorems/f60d7a8d-f09f-518a-a55f-85939da2ae42
-- title:
--   A map continuous on the closed unit disk is in $L^4$ of the open disk
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk, and $E$ a real normed space. If $f:\mathbb{C}\to E$ is continuous on $\bar D$, then
--   $$f\in L^4(D;E).$$
--
--   Role: puts maps that are smooth or continuous on the closed disk into the $L^4$ spaces on which the Sobolev jets on the unit disk are built.
--
--   **Formalization Note** The measure on $D$ is `diskMeasure` (Lebesgue measure restricted to `ball 0 1`), $\bar D$ is `closedBall 0 1`, and membership is `MemLp f 4 diskMeasure`.
-- source:
--   Standard

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A map continuous on the closed unit disk `D̄` is in `L⁴` of the open unit disk: `f ∈ L⁴(D)`
(with Lebesgue measure on `D`). -/
theorem memLp_four_diskMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
