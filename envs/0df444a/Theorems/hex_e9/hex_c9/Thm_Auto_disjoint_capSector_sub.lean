-- Prove2me | Theorems.hex_e9.hex_c9.Thm_Auto_disjoint_capSector_sub
-- name    : Auto.disjoint_capSector_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:26:36.708838+00:00
-- url     : https://prove2.me/theorems/e9c9cca1-9c8c-5c68-ba33-219160ab99be
-- title:
--   Auto: disjoint cap Sector sub
-- statement:
--   **(3.9)**: a self-difference set and a difference set of two distinct caps are
--   disjoint.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L279-L291
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L279-L291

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
open scoped Pointwise

theorem Auto.disjoint_capSector_sub {w : ℝ} (hw : 0 < w) {I J K : Set ℝ}
    (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ w)
    (hJK : ∀ s ∈ J, ∀ t ∈ K, 10 * w ≤ |s - t|) :
    Disjoint (capSector w I - capSector w I) (capSector w J - capSector w K) := by sorry
