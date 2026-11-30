-- Prove2me | Theorems.hex_fa.hex_40.Thm_Kyprianou_Ch06_Bridges_exponentialJointKernelGenericTransportV2
-- name    : Kyprianou.Ch06.Bridges.exponentialJointKernelGenericTransportV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:54:50.202884+00:00
-- url     : https://prove2.me/theorems/fa407d79-6c33-5d35-ae20-6fb14621e67d
-- title:
--   Generic signed kernel transport through the exponential-time Lévy measure
-- statement:
--   Push forward the exponential time-weighted product law, using the density exp(-pt)/t, along the joint time and process evaluation. Integrability of the truncated first moment and zero spatial-axis mass follow by Tonelli. For every integrable measurable kernel restricted to a Borel spatial set, transport its integral by map, withDensity and product integration. This includes the characteristic kernels.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.exponentialJointKernelGenericTransportV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y : Real → Omega → Real)
    (p : Real) (hp : 0 < p)
    (hy : Measurable (fun q : Real × Omega => Y q.1 q.2))
    (hzero : ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | Y r w = 0} = 0)
    (hsmall : (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |Y r w|)) ∂P ∂volume) < ⊤)
    :
    ∃ J : Measure (NNReal × Real),
      J {z | z.2 = 0} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ (v t : Real) (S : Set Real), MeasurableSet S →
        (∫ z, Complex.exp (Complex.I *
          (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J.restrict {z | z.2 ∈ S}) =
        ∫ r in Ioi (0 : Real), ∫ w,
          {w | Y r w ∈ S}.indicator (fun w =>
            (Complex.exp (Complex.I * (↑(v*r+t*Y r w) : Complex))-1) *
              Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) ∧
      (∀ (f : NNReal × Real → Complex) (S : Set Real), Measurable f →
        MeasurableSet S → Integrable f (J.restrict {z | z.2 ∈ S}) →
        (∫ z in {z | z.2 ∈ S}, f z ∂J) =
          ∫ r in Ioi (0 : Real), ∫ w,
            {w | Y r w ∈ S}.indicator (fun w =>
              f (r.toNNReal,Y r w) *
                Complex.exp (↑(-p*r) : Complex)/(↑r : Complex)) w ∂P ∂volume) := by
  sorry
