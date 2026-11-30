-- Prove2me | Theorems.hex_f8.hex_ab.Thm_PretorsionImageClosed_length_lt_of_epi
-- name    : PretorsionImageClosed.length_lt_of_epi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T00:30:36.538037+00:00
-- url     : https://prove2.me/theorems/f8ab5ce6-237b-43aa-87d6-421663aa5920
-- title:
--   Pretorsion Image Closed: length lt of epi
-- statement:
--   The Pretorsion Image Closed construction uses the length lt of epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Length/Basic.lean#L63-L64
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Length/Basic.lean#L63-L64

module
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasLength C]

theorem PretorsionImageClosed.length_lt_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (h : ¬ IsIso f) : length Y < length X := by sorry
