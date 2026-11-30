-- Prove2me | Theorems.hex_dd.hex_cb.Thm_Kyprianou_Ch06_stableSupremumExponentialClockTransform
-- name    : Kyprianou.Ch06.stableSupremumExponentialClockTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:25:37.909143+00:00
-- url     : https://prove2.me/theorems/ddcb1f71-01c5-5400-bedc-ef24d4c67a87
-- title:
--   Stable supremum transform at exponential time
-- statement:
--   The stable supremum transform is continuous, bounded between zero and one, and its exponential-clock average equals the ascending root divided by that root plus the spatial Laplace parameter.
-- source:
--   Kyprianou (2006), Chapter 6 stable supremum; exponential-clock law and Laplace exponent.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableSupremumExponentialClockTransform
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hneg : nu (Ici (0 : ℝ)) = 0)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    let f := fun t : ℝ => ∫ w, Real.exp (-theta * runningMaximum X t.toNNReal w) ∂P
    Continuous f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
      ∀ p : ℝ, 0 < p →
        (∫ t, f t ∂expMeasure p) = p ^ (1 / alpha) / (p ^ (1 / alpha) + theta) := by
  sorry
end Kyprianou.Ch06
