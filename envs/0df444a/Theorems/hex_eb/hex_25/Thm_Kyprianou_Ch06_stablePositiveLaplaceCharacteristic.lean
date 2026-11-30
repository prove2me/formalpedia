-- Prove2me | Theorems.hex_eb.hex_25.Thm_Kyprianou_Ch06_stablePositiveLaplaceCharacteristic
-- name    : Kyprianou.Ch06.stablePositiveLaplaceCharacteristic
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:51:48.925953+00:00
-- url     : https://prove2.me/theorems/eb258d45-90e9-5111-8341-a05ffe72e4a4
-- title:
--   Stable positive Laplace transform determines its characteristic function
-- statement:
--   Stable positive Laplace transform determines its characteristic function
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332. Fourier inversion of the spectrally negative stable characteristic function.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stablePositiveLaplaceCharacteristic
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    ∀ u : ℝ, charFun (P.map (X 1)) u =
      Complex.exp (((u : ℂ) * Complex.I) ^ (alpha : ℂ)) := by
  sorry
end Kyprianou.Ch06
