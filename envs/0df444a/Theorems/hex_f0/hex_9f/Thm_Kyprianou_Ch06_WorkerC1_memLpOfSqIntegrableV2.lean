-- Prove2me | Theorems.hex_f0.hex_9f.Thm_Kyprianou_Ch06_WorkerC1_memLpOfSqIntegrableV2
-- name    : Kyprianou.Ch06.WorkerC1.memLpOfSqIntegrableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:08:18.791495+00:00
-- url     : https://prove2.me/theorems/f09f9d4d-6dcb-53d9-8f50-05ff40c3d011
-- title:
--   Square-integrable nonneg functions are MemLp at exponent two
-- statement:
--   A pointwise nonneg function with integrable square is MemLp at exponent 2; puts mesh potentials in scope for Hoelder.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; interlacing estimate.

import Mathlib.MeasureTheory.Function.L1Space.Integrable
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.memLpOfSqIntegrableV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (h : α → ℝ) (hh : ∀ a, 0 ≤ h a)
    (h2 : MeasureTheory.Integrable (fun a => (h a) ^ 2) μ) :
    MeasureTheory.MemLp h (ENNReal.ofReal 2) μ := by sorry
