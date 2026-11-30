-- Prove2me | Theorems.hex_eb.hex_41.Thm_Auto_psiCoeff_eq_zero_of_notMem
-- name    : Auto.psiCoeff_eq_zero_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:58.546152+00:00
-- url     : https://prove2.me/theorems/eb4146ed-4b60-526e-80df-246887d063d0
-- title:
--   Auto: psi Coeff eq zero of not Mem
-- statement:
--   The Auto construction uses the psi Coeff eq zero of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1056-L1074
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1056-L1074

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.psiCoeff_eq_zero_of_notMem (s : ℕ) {n : ℤ}
    (hn : n ∉ Set.Icc (⌊(2 : ℝ) ^ s / 2⌋) (⌈(2 : ℝ) ^ s * 2⌉)) :
    psi (((2:ℝ)⁻¹) ^ s * n) = 0 := by sorry
