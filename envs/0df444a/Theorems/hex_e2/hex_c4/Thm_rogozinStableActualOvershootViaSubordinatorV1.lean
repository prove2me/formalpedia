-- Prove2me | Theorems.hex_e2.hex_c4.Thm_rogozinStableActualOvershootViaSubordinatorV1
-- name    : rogozinStableActualOvershootViaSubordinatorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:35:35.389262+00:00
-- url     : https://prove2.me/theorems/e2c442ad-d4ea-5e64-ae42-ee5a852864e4
-- title:
--   rogozinStableActualOvershootViaSubordinatorV1
-- statement:
--   Automatically extracted helper theorem rogozinStableActualOvershootViaSubordinatorV1 from oversized parent candidate 86a583f8c77650894f2935bd2027b5625ecffc635aff3e67951e62988ba2516f.
-- source:
--   candidate-decomposition:bd01dd12-41ee-50cb-93e9-6e9bbb5fb832:86a583f8c77650894f2935bd2027b5625ecffc635aff3e67951e62988ba2516f

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem rogozinStableActualOvershootViaSubordinatorV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha rho beta : Real)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hBeta : -1 < beta ∧ beta < 1)
    (hBetaZeroAtOne : alpha = 1 → beta = 0)
    (hStableSymmetry :
      alpha ≠ 1 →
        rho = 1 / 2 +
          Real.arctan (beta * Real.tan (Real.pi * alpha / 2)) /
            (Real.pi * alpha))
    (hRho : 0 < rho ∧ rho < 1)
    (hStableRange : 0 < alpha * rho ∧ alpha * rho < 1 ∧
      0 < alpha * (1 - rho) ∧ alpha * (1 - rho) < 1)
    (hStableScaling : ∀ t : NNReal, 0 < t →
      ∀ B : Set Real, MeasurableSet B →
      P {omega | X t omega ∈ B} =
        P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hBothJumps : 0 < Pi (Set.Ioi 0) ∧ 0 < Pi (Set.Iio 0))
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    (∀ x y : ℝ, x < 1 → 0 ≤ y → P {w | let tau := firstUpOfOne X x w
      tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
        let p := alpha*rho
        let a := 1-x
        ∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
          (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) ∧
    (∀ x y : ℝ, 0 < x → 0 ≤ y → P {w | let tau := firstDownOfZero X x w
      tau ≠ ⊤ ∧ -(x + X (tau.untopD 0) w) ≤ y} =
        let p := alpha*(1-rho)
        let a := x
        ∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
          (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) := by sorry
