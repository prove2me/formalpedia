-- Prove2me | Theorems.hex_fe.hex_46.Thm_Auto_integral_mul_le_nrm2
-- name    : Auto.integral_mul_le_nrm2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:10:49.141237+00:00
-- url     : https://prove2.me/theorems/fe468852-61db-5df1-ba11-a78988fd02a7
-- title:
--   Auto: integral mul le nrm2
-- statement:
--   Cauchy-Schwarz in `L^2` norm form.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2475-L2487
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2475-L2487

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

theorem Auto.integral_mul_le_nrm2 {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable (fun x ↦ a x ^ 2) μ) (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ≤ nrm2 μ a * nrm2 μ b := by sorry
