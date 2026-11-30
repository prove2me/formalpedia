-- Prove2me | Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple
-- name    : Auto.integrable_quadruple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:34.432477+00:00
-- url     : https://prove2.me/theorems/de511f82-58a4-5e00-9256-36cdb7e6a4c6
-- title:
--   Auto: integrable quadruple
-- statement:
--   A product of four members of `L^4` is integrable.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L879-L882
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L879-L882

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

theorem Auto.integrable_quadruple {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ f i x * f j x * conj (f k x * f l x)) μ := by sorry
