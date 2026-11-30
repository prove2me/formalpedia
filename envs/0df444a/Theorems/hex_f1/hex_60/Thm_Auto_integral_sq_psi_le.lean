-- Prove2me | Theorems.hex_f1.hex_60.Thm_Auto_integral_sq_psi_le
-- name    : Auto.integral_sq_psi_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:02:14.879132+00:00
-- url     : https://prove2.me/theorems/f160f62f-aee6-548b-a41a-4c3e24a7dbb8
-- title:
--   Auto: integral sq psi le
-- statement:
--   The mass of the squared cone cutoff is at most its support length.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L257-L278
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L257-L278

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]

theorem Auto.integral_sq_psi_le : (∫ x : ℝ, psi x ^ 2) ≤ 3 / 2 := by sorry
