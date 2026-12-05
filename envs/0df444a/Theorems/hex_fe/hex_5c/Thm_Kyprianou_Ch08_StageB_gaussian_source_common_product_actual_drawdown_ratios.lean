-- Prove2me | Theorems.hex_fe.hex_5c.Thm_Kyprianou_Ch08_StageB_gaussian_source_common_product_actual_drawdown_ratios
-- name    : Kyprianou.Ch08.StageB.gaussian_source_common_product_actual_drawdown_ratios
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:09:56.881927+00:00
-- url     : https://prove2.me/theorems/fe5cb891-c37b-517a-a0e1-da36ded23859
-- title:
--   Actual descending ladder ratios on one completed exponential product
-- statement:
--   For a real Lévy process with positive Gaussian variance, use one sample space with a unit exponential calendar coordinate. Its completed natural filtration carries a fixed actual descending local clock and bivariate exponent. For every positive rate and nonnegative height parameter, rescale the independent calendar coordinate to that rate. The terminal drawdown Laplace transform is the corresponding ratio of this same descending exponent.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch06_real_levy_triplet_left_limits_on_independent_product
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_d4.hex_a6.Thm_Kyprianou_Ch06_wienerHopfActualLadderRatiosV2
import Theorems.hex_db.hex_a1.Thm_Kyprianou_Ch08_StageB_unit_exponential_product_calendar_clock

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch05 Kyprianou.Ch08.StageB

/-- Keep the actual descending local time fixed while varying the
independent exponential calendar rate on one completed product space. -/

theorem Kyprianou.Ch08.StageB.gaussian_source_common_product_actual_drawdown_ratios {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X XL : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ₂ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ₂ ν)
    (hLeft : IsLeftLimitVersion P X XL) (hσ : 0 < σ₂) :
    let Q := P.prod (expMeasure 1)
    let B := NullMeasurableSpace (Ω × ℝ) Q
    let Y : ℝ≥0 → B → ℝ := fun t z => X t z.1
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace B))
        (L : ℝ≥0 → B → ℝ≥0) (kd : ℂ → ℂ → ℂ),
      Kyprianou.Ch03.IsCompletedNaturalFiltration Q.completion
        (fun t z => if t = 0 then 0 else Y t z) F ∧
      IsAdmissibleLocalTimeAtMaximum Q.completion (fun t => F t) (fun t z => -Y t z) L ∧
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : ℝ≥0,
        (∫ z, let t := inverseLocalTime L r z
          if t = ⊤ then (0 : ℂ) else
            Complex.exp (-a * (↑(((t.untopD 0) : ℝ≥0) : ℝ) : ℂ) -
              b * (↑(runningMaximum (fun s w => -Y s w) (t.untopD 0) z) : ℂ))
          ∂Q.completion) = Complex.exp (-(↑(r : ℝ) : ℂ) * kd a b)) ∧
      ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {b | 0 < b.re}) ∧
      ∀ (p β : ℝ), 0 < p → 0 ≤ β →
        let e : B → ℝ≥0 := fun z => (z.2 / p).toNNReal
        kd (p : ℂ) (β : ℂ) ≠ 0 ∧
        (∫ z, Complex.exp ((β : ℂ) * (↑(Y (e z) z - runningMaximum Y (e z) z) : ℂ))
          ∂Q.completion) = kd (p : ℂ) 0 / kd (p : ℂ) (β : ℂ) := by sorry
