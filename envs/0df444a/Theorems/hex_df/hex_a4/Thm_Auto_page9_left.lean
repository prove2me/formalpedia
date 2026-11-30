-- Prove2me | Theorems.hex_df.hex_a4.Thm_Auto_page9_left
-- name    : Auto.page9_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:57.330998+00:00
-- url     : https://prove2.me/theorems/dfa4dcf6-0b71-5ead-900b-71b766038a26
-- title:
--   Auto: page9 left
-- statement:
--   Left-hand side of the page 9 pairing.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2188-L2202
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2188-L2202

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
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.page9_left {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ x, bigH f x ^ 2 ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
          (∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).re := by sorry
