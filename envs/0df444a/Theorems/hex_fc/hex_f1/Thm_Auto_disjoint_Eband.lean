-- Prove2me | Theorems.hex_fc.hex_f1.Thm_Auto_disjoint_Eband
-- name    : Auto.disjoint_Eband
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:46:51.227773+00:00
-- url     : https://prove2.me/theorems/fcf1bff0-dcc8-50bd-ba58-fd39bba2caa5
-- title:
--   Auto: disjoint Eband
-- statement:
--   Bands four apart are disjoint.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L380-L393
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L380-L393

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

theorem Auto.disjoint_Eband {D : ℝ} (hD : 0 < D) {s s' : ℕ} (h : s + 4 ≤ s') :
    Disjoint (Eband D s) (Eband D s') := by sorry
