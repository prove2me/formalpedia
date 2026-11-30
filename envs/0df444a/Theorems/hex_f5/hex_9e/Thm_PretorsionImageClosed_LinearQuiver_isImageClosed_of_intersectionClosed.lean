-- Prove2me | Theorems.hex_f5.hex_9e.Thm_PretorsionImageClosed_LinearQuiver_isImageClosed_of_intersectionClosed
-- name    : PretorsionImageClosed.LinearQuiver.isImageClosed_of_intersectionClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:11:18.486827+00:00
-- url     : https://prove2.me/theorems/f59e0e54-4975-43d1-8913-cfde98f8e687
-- title:
--   Linear Quiver: is Image Closed of intersection Closed
-- statement:
--   Theorem 5.5, (⇐).
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/ImageClosed.lean#L120-L143
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/ImageClosed.lean#L120-L143

module
public import Definitions.hex_95.hex_7e.Def_PretorsionImageClosed_LinearQuiver_SummandReduction
public import Definitions.hex_a2.hex_04.Def_PretorsionImageClosed_Realizations_TheoremA
public import Definitions.hex_3a.hex_55.Def_PretorsionImageClosed_LinearQuiver_ImageClosed
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}

theorem PretorsionImageClosed.LinearQuiver.isImageClosed_of_intersectionClosed (C : Subcategory (Statement.LinRep k n))
    (hC : IntersectionClosed C) : C.IsImageClosed := by sorry
