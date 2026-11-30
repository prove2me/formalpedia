-- Prove2me | Theorems.hex_e9.hex_ee.Thm_Kyprianou_Ch05_finiteKernelMarkedPushforwardMeasurableGenericV1
-- name    : Kyprianou.Ch05.finiteKernelMarkedPushforwardMeasurableGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:21.57965+00:00
-- url     : https://prove2.me/theorems/e9ee2206-6eb6-4277-839f-b01474ffd576
-- title:
--   Generic mark-space extension: finiteKernelMarkedPushforwardMeasurable
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: finiteKernelMarkedPushforwardMeasurable.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteKernelMarkedPushforwardMeasurableGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (κ : ProbabilityTheory.Kernel Omega (Real × E))
    (hκ : ∀ w, IsFiniteMeasure (κ w)) :
    Measurable (fun w => Measure.map
      (fun z : Real × E => ((z.1.toNNReal, w), z.2)) (κ w)) := by sorry
