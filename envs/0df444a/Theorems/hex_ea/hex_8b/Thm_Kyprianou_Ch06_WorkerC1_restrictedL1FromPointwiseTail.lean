-- Prove2me | Theorems.hex_ea.hex_8b.Thm_Kyprianou_Ch06_WorkerC1_restrictedL1FromPointwiseTail
-- name    : Kyprianou.Ch06.WorkerC1.restrictedL1FromPointwiseTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:58:24.325719+00:00
-- url     : https://prove2.me/theorems/ea8b2b79-0924-4b7b-89c7-b5c90074e0d3
-- title:
--   Restricted L1 from pointwise tail
-- statement:
--   If Zn=Vn-Bn and Zm=Vm-Bm pointwise with Bn,Bm>=0, then restricted integral |∫_E(Zn-Zm)| ≤ ∫_E|Vn-Vm| + ∫_E Bn + ∫_E Bm. Composes pointwiseAbsSubLeOfTailDecomp 84571f6b with restrictedIntegralAbsSubLe ab2fb153 for 93e42cef Conj4 (board M16 0d1689fc).
-- source:
--   Kyprianou Ch.6 regular Conj4 L1 assembly; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.restrictedL1FromPointwiseTail {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (Zn Zm Vn Vm Bn Bm : Omega → Real) (E : Set Omega) (hZn : ∀ w, Zn w = Vn w - Bn w) (hZm : ∀ w, Zm w = Vm w - Bm w) (hBn : ∀ w, 0 ≤ Bn w) (hBm : ∀ w, 0 ≤ Bm w) (hVnVm : Integrable (fun w => Vn w - Vm w) P) (hBnInt : Integrable Bn P) (hBmInt : Integrable Bm P) (hZnZm : Integrable (fun w => Zn w - Zm w) P) : |∫ w in E, (Zn w - Zm w) ∂P| ≤ ∫ w in E, |Vn w - Vm w| ∂P + ∫ w in E, Bn w ∂P + ∫ w in E, Bm w ∂P := by sorry
