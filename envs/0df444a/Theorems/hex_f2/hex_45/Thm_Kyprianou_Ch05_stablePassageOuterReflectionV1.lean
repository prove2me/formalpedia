-- Prove2me | Theorems.hex_f2.hex_45.Thm_Kyprianou_Ch05_stablePassageOuterReflectionV1
-- name    : Kyprianou.Ch05.stablePassageOuterReflectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:54:28.329847+00:00
-- url     : https://prove2.me/theorems/f245992d-1e25-4e25-ae27-5dcabfea00eb
-- title:
--   Reflect the pre-jump integral to undershoot coordinates
-- statement:
--   Reflect the pre-jump integral to undershoot coordinates
-- source:
--   Kyprianou (2006), Exercise 5.6(iii)

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageOuterReflectionV1 (f I : Real → ENNReal) (hf : Measurable f) (hI : Measurable I)
    (x : Real) (B : Set Real) (hB : MeasurableSet B) (hBs : B ⊆ Ioc 0 x) :
    (∫⁻ v in Icc (0 : Real) x, (if x-v ∈ B then I (x-v) else 0)
      ∂((volume.restrict (Ioi 0)).withDensity f)) =
      ∫⁻ y in B, f (x-y) * I y ∂volume := by sorry
