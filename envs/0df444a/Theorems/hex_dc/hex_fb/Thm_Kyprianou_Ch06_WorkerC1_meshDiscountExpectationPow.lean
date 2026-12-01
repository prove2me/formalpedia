-- Prove2me | Theorems.hex_dc.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_meshDiscountExpectationPow
-- name    : Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:23:44.204019+00:00
-- url     : https://prove2.me/theorems/dcfbc826-9423-5be5-87f5-743b1928421c
-- title:
--   Mesh discount expectation power from renewal step
-- statement:
--   Mesh renewal expectation power: with the full contact-mesh Strong-Markov restart data, the discounted expectations satisfy E[D_{k,i}] = E[D_{k,1}]^i. Bridges meshRenewalOneStep (multiplicative step) and renewalExpectationPow (pure pow) to supply hExp for finiteMomentAssemblyFromRenewalStep in 93e42cef.
-- source:
--   Kyprianou Ch.6 regular-branch renewal; board M16 post 0d1689fc and interlace plan 33a34c75; extracted from work_fix30.lean renewal assembly to keep files under 150 lines.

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
open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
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
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (H : Nat → Nat → (NNReal → Real) → WithTop NNReal)
    (hHm : ∀ n i, Measurable (H n i))
    (hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w)
    (hRestart : ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w}))
    (hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w)
    (hstep : ∀ n i w, T n i w + (d n : WithTop NNReal) ≤ T n (i + 1) w)
    (k : Nat) :
    ∀ i : Nat, (∫ w, (if T k i w = ⊤ then (0:Real) else Real.exp (-(((T k i w).untopD 0 : NNReal):Real))) ∂P)
      = (∫ w, (if T k 1 w = ⊤ then (0:Real) else Real.exp (-(((T k 1 w).untopD 0 : NNReal):Real))) ∂P) ^ i := by sorry
