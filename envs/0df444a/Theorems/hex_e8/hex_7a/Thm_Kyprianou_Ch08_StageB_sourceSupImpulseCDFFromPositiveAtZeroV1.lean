-- Prove2me | Theorems.hex_e8.hex_7a.Thm_Kyprianou_Ch08_StageB_sourceSupImpulseCDFFromPositiveAtZeroV1
-- name    : Kyprianou.Ch08.StageB.sourceSupImpulseCDFFromPositiveAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:03:04.412595+00:00
-- url     : https://prove2.me/theorems/e87ab9bf-b5f6-5765-b7bf-97f8448cdc04
-- title:
--   The actual nonsingular fixed-grid occupation CDF at zero discount
-- statement:
--   At a fixed nonsingular grid, the actual positive-discount impulse occupation CDF identity implies the same scale secant formula at zero. There is no additional time measurability assumption.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSupImpulseCDFFromPositiveAtZeroV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (hW : Kyprianou.Ch08.StageB.HasSourceScaleFamily ψ W)
    (x a d y : ℝ) (hxa : x ≤ a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hd : 0 < d)
    (hStep : W 0 a < W 0 (a+d)) :
    let g := fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin D.X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve D.X x a d t w}
    let J := fun q z : ℝ => ∫ t in (0:ℝ)..z, W q t
    (∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * g t ∂positiveTimeLebesgue) =
        ENNReal.ofReal (W q (a-x) * ((J q (y+d)-J q y)/(W q (a+d)-W q a)) -
          J q (max (y-x) 0))) →
    (∫⁻ t : ℝ≥0, g t ∂positiveTimeLebesgue) =
      ENNReal.ofReal (W 0 (a-x) * ((J 0 (y+d)-J 0 y)/(W 0 (a+d)-W 0 a)) -
        J 0 (max (y-x) 0)) := by sorry
