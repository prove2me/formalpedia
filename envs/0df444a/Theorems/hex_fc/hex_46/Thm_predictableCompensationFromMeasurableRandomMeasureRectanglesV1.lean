-- Prove2me | Theorems.hex_fc.hex_46.Thm_predictableCompensationFromMeasurableRandomMeasureRectanglesV1
-- name    : predictableCompensationFromMeasurableRandomMeasureRectanglesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:52:22.960156+00:00
-- url     : https://prove2.me/theorems/fc462101-49fb-5b22-bbec-856ab56af8ba
-- title:
--   Predictable marked compensation from conditional rectangle means
-- statement:
--   For a measurable random measure of chronological marks, its unconditional intensity and the conditional expected counts of future rectangles determine the compensator of all nonnegative Borel predictable kernels. A Poisson random measure structure is not required.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Theorems.hex_d3.hex_1d.Thm_AvramDividend_Classical_avram_wave4_p1_finite_marked_predictable_measure_unique
import Theorems.hex_8b.hex_ad.Thm_AvramDividend_Classical_ripple_predictable_le_ambient_product
open MeasureTheory ProbabilityTheory Filter Topology LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem predictableCompensationFromMeasurableRandomMeasureRectanglesV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (psi : Real → E → Omega → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Omega) × E => psi (z.1.1 : Real) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ omega, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
        psi z.1 z.2 omega ∂(R omega)) ∂P) =
      (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
        (∫⁻ x, psi s x omega ∂levyMeasure) ∂volume) ∂P) := by sorry
