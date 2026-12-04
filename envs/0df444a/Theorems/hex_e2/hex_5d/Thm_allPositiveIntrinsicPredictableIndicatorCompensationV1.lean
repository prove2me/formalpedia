-- Prove2me | Theorems.hex_e2.hex_5d.Thm_allPositiveIntrinsicPredictableIndicatorCompensationV1
-- name    : allPositiveIntrinsicPredictableIndicatorCompensationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:12:55.099026+00:00
-- url     : https://prove2.me/theorems/e25d4dd8-dc86-584a-8ffd-7a2706b8921c
-- title:
--   Predictable compensation for all positive-time actual-jump indicators
-- statement:
--   Use the actual pathwise marked jump measure. The unconditional and conditional rectangle means determine all Borel predictable indicator compensators on a bounded horizon; section-count measurability and monotone convergence then remove the horizon. Chronological time zero and mark zero have no intensity or actual jump atoms.

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_fc.hex_46.Thm_predictableCompensationFromMeasurableRandomMeasureRectanglesV1
import Theorems.hex_77.hex_9b.Thm_intrinsicJumpGraphCountAEMeasurableAllPathsV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_52.hex_f2.Thm_intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
open MeasureTheory Set
set_option autoImplicit false


open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped ENNReal NNReal Topology

theorem allPositiveIntrinsicPredictableIndicatorCompensationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X L : NNReal → Ω → ℝ) (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hX : ∀ t, Measurable (X t)) (hL0 : Measurable (L 0))
    (hR : ∀ w t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun r => X r w) (𝓝[<] t) (𝓝 (L t w)))
    (hmR : ∀ w, Measurable (fun t => X t w)) (hmL : ∀ w, Measurable (fun t => L t w))
    (hMean : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (∫⁻ w, pathJumpMeasure X L w S ∂P) = referenceIntensity ν S)
    (hRect : ∀ (u v : NNReal) (B : Set ℝ) (A : Set Ω),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ w, pathJumpMeasure X L w (Ioc (u : ℝ) (v : ℝ) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (u : ℝ) (v : ℝ) ×ˢ B) * P A)
    (E : Set ((NNReal × Ω) × ℝ)) (hE : MeasurableSet[F.predictable.prod inferInstance] E) :
    let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
    AEMeasurable (fun w => pathJumpMeasure X L w (S w)) P ∧
      (∫⁻ w, pathJumpMeasure X L w (S w) ∂P) =
        ∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z : ℝ | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P  := by sorry
