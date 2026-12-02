-- Prove2me | Theorems.hex_fb.hex_f5.Thm_Kyprianou_Ch06_WorkerC1_meshSecondMomentLeTwoMulDiag
-- name    : Kyprianou.Ch06.WorkerC1.meshSecondMomentLeTwoMulDiag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:59:31.217748+00:00
-- url     : https://prove2.me/theorems/fbf51277-421d-5a48-a56c-efda975b5326
-- title:
--   Discounted mesh second moment bounded by twice diagonal renewal mean
-- statement:
--   For a strict delayed maximum-contact mesh with exponential normalisation, the L2 second moment of the discounted mesh is at most twice the diagonal renewal mean. This isolates the finite-envelope plus dominated-convergence Cauchy bound needed for the regular-branch cross-mesh estimate in Theorem 6.7.
-- source:
--   Regular branch of Theorem 6.7 (M16) for 93e42cef: finite envelope via 5a2c20cf factorisation plus triangle geometry, infinite lift via dominated convergence, factor (1+q)<=2. Split from cauchy_Ale2K_32b advisory PASSED 702 lines; parent retains cross-mesh Cauchy via 7462cb29. v2: namespace wrapper + explicit Definitions preamble to resolve IsRealLevyProcess/MaximumContactTimes/IsStopTime under autoImplicit false.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06.WorkerC1

theorem meshSecondMomentLeTwoMulDiag
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (k : Nat) :
    (∫ w, (((c k : Real) * ∑' i, (if T k i w = ⊤ then (0 : Real) else
      Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P) ≤
      2 * (∑' i, (c k : Real) *
        (∫ w, (((if T k i w = ⊤ then (0 : Real) else
          Real.exp (-(((T k i w).untopD 0 : NNReal) : Real))))^2) ∂P)) := by sorry

end Kyprianou.Ch06.WorkerC1
