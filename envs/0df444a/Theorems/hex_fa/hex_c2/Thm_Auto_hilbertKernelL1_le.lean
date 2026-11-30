-- Prove2me | Theorems.hex_fa.hex_c2.Thm_Auto_hilbertKernelL1_le
-- name    : Auto.hilbertKernelL1_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:05:10.45591+00:00
-- url     : https://prove2.me/theorems/fac2bd7d-79ee-5b2e-ae21-e39454f1a444
-- title:
--   Auto: hilbert Kernel L1 le
-- statement:
--   **Lemma 2.1**, estimate (2.4): `A_N ≤ 4 (1 + log N)`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L314-L383
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L314-L383

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate

theorem Auto.hilbertKernelL1_le (N : ℕ) : hilbertKernelL1 N ≤ 4 * (1 + Real.log N) := by sorry
