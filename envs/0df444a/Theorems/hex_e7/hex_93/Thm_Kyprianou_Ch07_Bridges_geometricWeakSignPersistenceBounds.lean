-- Prove2me | Theorems.hex_e7.hex_93.Thm_Kyprianou_Ch07_Bridges_geometricWeakSignPersistenceBounds
-- name    : Kyprianou.Ch07.Bridges.geometricWeakSignPersistenceBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:38:23.383816+00:00
-- url     : https://prove2.me/theorems/e7939403-a19d-4c29-93e7-f22f48cca603
-- title:
--   Geometric strict negative persistence bounds for IID walks
-- statement:
--   Adjoin an independent geometric clock of parameter 1-q using the proved product-walk construction. The weak positive signed factor supplies the strict negative persistence probability up to this clock. Survival for every positive integer implies survival to the clock. Conversely, survival to the clock either includes the first N steps or the clock is less than N. The geometric tail gives probability 1-q^N for the latter exceptional event.
-- source:
--   Kyprianou (2006), Theorem 7.1, discrete signed Wiener-Hopf factors.

import Theorems.hex_7f.hex_f5.Thm_Kyprianou_Ch06_geometricProductWalk
import Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
import Theorems.hex_fe.hex_61.Thm_Kyprianou_Ch06_geometricKillingSurvivalTail
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.geometricWeakSignPersistenceBounds {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (q : Real) (hq : 0 < q) (hq1 : q < 1) :
    ∃ r : ENNReal, r ≤ 1 ∧
      r.toReal = Real.exp (-(∑' n : Nat, q^(n+1)/(n+1:Real)*
        (P {w | 0 ≤ S (n+1) w}).toReal)) ∧
      P {w | ∀ j : Nat, 0<j → S j w<0} ≤ r ∧
      ∀ N : Nat, r ≤ P {w | ∀ j : Nat, 0<j → j≤N → S j w<0} +
        ENNReal.ofReal (1-q^N) := by
  sorry
