-- Prove2me | Theorems.hex_ec.hex_de.Thm_P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848
-- name    : P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:48:28.345288+00:00
-- url     : https://prove2.me/theorems/ecdeda54-cef4-5f76-b2d3-d721d4e7a6d8
-- title:
--   P2 M Auto disjoint add of disjoint sub  4b8756057848: P2 M Auto disjoint add of disjoint sub  4b8756057848
-- statement:
--   Disjoint difference sets give disjoint crossed sum sets. The special case with `A = C`
--   is `disjoint_add_of_disjoint_sub`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1469-L1481
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1469-L1481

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848 {V : Type*} [AddCommGroup V] {A B C D : Set V}
    (h : Disjoint (A - B) (C - D)) : Disjoint (A + D) (C + B) := by sorry

alias «Auto».«disjoint_add_of_disjoint_sub'» := P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848
