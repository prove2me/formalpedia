-- Prove2me | Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
-- name    : Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:53:54.09917+00:00
-- url     : https://prove2.me/theorems/fb16f71e-101f-5025-ae56-164748775050
-- title:
--   Adaptedness and integrability of discounted delayed mesh potentials
-- statement:
--   A positive-spacing sequence of extended stopping epochs has measurable discounts, an integrable full discounted potential with integrable square, and adapted integrable cumulative discounted potentials.
-- source:
--   Stopping-time truncation and geometric discount domination.

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (d c : NNReal) (hd : 0 < d) (T : Nat → Omega → WithTop NNReal)
    (hStop : ∀ i, IsStopTime F (T i))
    (hstep : ∀ i w, T i w + (d : WithTop NNReal) ≤ T (i+1) w) :
    let D (i : Nat) (w : Omega) : Real :=
      if T i w = ⊤ then 0 else Real.exp (-(((T i w).untopD 0 : NNReal) : Real))
    let V (w : Omega) : Real := (c : Real) * ∑' i, D i w
    let Z (t : NNReal) (w : Omega) : Real :=
      (c : Real) * ∑' i, if T i w ≤ (t : WithTop NNReal) then D i w else 0
    (∀ i, Measurable (D i)) ∧ Measurable V ∧ Integrable V P ∧ Integrable (fun w => (V w)^2) P ∧
      ∀ t, Measurable[F t] (Z t) ∧ Integrable (Z t) P := by
  sorry
