-- Prove2me | Theorems.hex_dc.hex_4d.Thm_Auto_signedSum_eq_sum_sign
-- name    : Auto.signedSum_eq_sum_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:23.19156+00:00
-- url     : https://prove2.me/theorems/dc4de207-9441-5662-975c-2d56c1d969c7
-- title:
--   Auto: signed Sum eq sum sign
-- statement:
--   The signed row vector as a signed sum over all indices.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1092-L1113
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1092-L1113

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
omit [MeasurableSpace α]

theorem Auto.signedSum_eq_sum_sign {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    signedSum f m x = -∑ n : Fin N, (((n : ℤ) - (m : ℤ)).sign : ℂ) * f n x := by sorry
