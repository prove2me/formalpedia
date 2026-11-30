-- Prove2me | Theorems.hex_e9.hex_b3.Thm_Kyprianou_Ch07_Bridges_integrableTransformedUnitMaxima
-- name    : Kyprianou.Ch07.Bridges.integrableTransformedUnitMaxima
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:58:32.722725+00:00
-- url     : https://prove2.me/theorems/e9b3d1d8-40cd-5ec0-bad9-293817d90729
-- title:
--   Integrable stationary one-sided transformed unit-block maxima
-- statement:
--   The countable-coordinate supremum of a continuous nonnegative one-Lipschitz transform of each shifted increment path is measurable and has stationary marginal law. The first-crossing maximal inequality and the layer-cake comparison give its integrability from the terminal transformed moment. The dense-prefix representation, right-continuity and the absolute compact path bound show that the same random variable dominates the transform at every actual time in the unit block.
-- source:
--   Kyprianou (2006), Exercise 7.2(iv).

import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.integrableTransformedUnitMaxima {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (g : Real → Real) (hg : Continuous g) (hg0 : g 0 = 0)
    (hgn : ∀ x, 0 ≤ g x) (hLip : ∀ x y : Real, g x ≤ g y + |y-x|)
    (hMoment : Integrable (fun w => g (X 1 w)) P) :
    ∃ M : Nat → Omega → Real,
      (∀ n, AEMeasurable (M n) P) ∧
      (∀ n, P.map (M n) = P.map (M 0)) ∧ Integrable (M 0) P ∧
      (∀ᵐ w ∂P, ∀ (n : Nat) (t : NNReal), (n : NNReal) ≤ t →
        t ≤ (n+1 : NNReal) → g (X t w - X n w) ≤ M n w) := by
  sorry
