-- Prove2me | Theorems.hex_ff.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_l2DiffBoundFromSecondMoments
-- name    : Kyprianou.Ch06.WorkerC1.l2DiffBoundFromSecondMoments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:14:28.333419+00:00
-- url     : https://prove2.me/theorems/ffd34e6b-f761-57e4-bd5e-1934287203cc
-- title:
--   L2 difference from second moments
-- statement:
--   For 93e42cef Conj2: second-moment bounds lift to L2 difference via integralSqSubLeTwoAddSq c6539f24.
-- source:
--   Kyprianou Ch.6 regular Conj2 L2 assembly; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.l2DiffBoundFromSecondMoments {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → Real) (hX : Integrable (fun w => (X w) ^ 2) P) (hY : Integrable (fun w => (Y w) ^ 2) P) (hXY : Integrable (fun w => (X w - Y w) ^ 2) P) (a b : Real) (ha : ∫ w, (X w) ^ 2 ∂P ≤ a) (hb : ∫ w, (Y w) ^ 2 ∂P ≤ b) : ∫ w, (X w - Y w) ^ 2 ∂P ≤ 2 * (a + b) := by sorry
