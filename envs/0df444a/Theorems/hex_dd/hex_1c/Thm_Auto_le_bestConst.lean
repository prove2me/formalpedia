-- Prove2me | Theorems.hex_dd.hex_1c.Thm_Auto_le_bestConst
-- name    : Auto.le_bestConst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:46.883561+00:00
-- url     : https://prove2.me/theorems/dd1cbb33-21ee-48f3-847d-0e9e3285c35e
-- title:
--   Auto: le best Const
-- statement:
--   The Auto construction uses the le best Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1346-L1349
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1346-L1349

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

theorem Auto.le_bestConst {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1) :
    nrm4 μ (fun x ↦ ∑ n, c n * f n x) ≤ bestConst μ f := by sorry
