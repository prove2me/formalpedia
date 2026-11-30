-- Prove2me | Theorems.hex_fc.hex_d5.Thm_Auto_integrable_sqFun_sq_mul_re
-- name    : Auto.integrable_sqFun_sq_mul_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:06:33.748353+00:00
-- url     : https://prove2.me/theorems/fcd5e472-69c8-5bea-8a27-70e731699c8e
-- title:
--   Auto: integrable sq Fun sq mul re
-- statement:
--   The Auto construction uses the integrable sq Fun sq mul re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1570-L1574
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1570-L1574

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

theorem Auto.integrable_sqFun_sq_mul_re {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (w : ℂ) (n n' : Fin N) :
    Integrable (fun x ↦ sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re) μ := by sorry
