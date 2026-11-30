-- Prove2me | Theorems.hex_eb.hex_eb.Thm_Auto_norm_sum_le_sqrt_mul_sqFun
-- name    : Auto.norm_sum_le_sqrt_mul_sqFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:05:28.088612+00:00
-- url     : https://prove2.me/theorems/ebebb43f-20fe-5edc-8ebe-b8a7c4aa629c
-- title:
--   Auto: norm sum le sqrt mul sq Fun
-- statement:
--   Pointwise Cauchy-Schwarz: `|∑_n c_n f_n(x)| ≤ √N · S(x)` whenever `‖c_n‖ ≤ 1`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L408-L426
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L408-L426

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
variable {α : Type*}

theorem Auto.norm_sum_le_sqrt_mul_sqFun {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (x : α) :
    ‖∑ n, c n * f n x‖ ≤ Real.sqrt N * sqFun f x := by sorry
