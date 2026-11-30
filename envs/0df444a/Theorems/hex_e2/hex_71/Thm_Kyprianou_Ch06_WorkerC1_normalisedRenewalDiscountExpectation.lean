-- Prove2me | Theorems.hex_e2.hex_71.Thm_Kyprianou_Ch06_WorkerC1_normalisedRenewalDiscountExpectation
-- name    : Kyprianou.Ch06.WorkerC1.normalisedRenewalDiscountExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:08:10.561121+00:00
-- url     : https://prove2.me/theorems/e271dd05-d0e4-5456-b644-97554d68904e
-- title:
--   Normalised renewal discount expectation
-- statement:
--   For a nonnegative sequence of measurable discounts dominated by a deterministic geometric sequence, a renewal factorisation of successive mean discounts implies that the mean normalised total discounted potential is one.
-- source:
--   Geometric series and dominated integral interchange.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_93.hex_18.Thm_Kyprianou_Ch06_WorkerC1_integralOfDominatedNonnegativeSeries
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.normalisedRenewalDiscountExpectation
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (D : Nat → Omega → Real) (c r : Real) (hc : 0 < c)
    (hr : 0 ≤ r ∧ r < 1) (hm : ∀ i, Measurable (D i))
    (hb : ∀ i w, 0 ≤ D i w ∧ D i w ≤ r^i)
    (h0 : ∀ w, D 0 w = 1)
    (hNorm : c = 1 - ∫ w, D 1 w ∂P)
    (hRenew : ∀ i, (∫ w, D (i+1) w ∂P) =
      (∫ w, D i w ∂P) * (∫ w, D 1 w ∂P)) :
    (∫ w, c * ∑' i, D i w ∂P) = 1 := by
  sorry
