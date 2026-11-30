-- Prove2me | Theorems.hex_f7.hex_26.Thm_Auto_phaseNorms_phaseChange
-- name    : Auto.phaseNorms_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:18.185953+00:00
-- url     : https://prove2.me/theorems/f7264ccf-74a1-5eda-816c-716c0068fd0d
-- title:
--   Auto: phase Norms phase Change
-- statement:
--   The Auto construction uses the phase Norms phase Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2578-L2594
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2578-L2594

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

theorem Auto.phaseNorms_phaseChange {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) : phaseNorms μ (phaseChange f c) = phaseNorms μ f := by sorry
