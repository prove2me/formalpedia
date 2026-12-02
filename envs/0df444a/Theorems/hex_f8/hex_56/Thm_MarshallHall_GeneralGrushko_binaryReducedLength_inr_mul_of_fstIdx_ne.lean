-- Prove2me | Theorems.hex_f8.hex_56.Thm_MarshallHall_GeneralGrushko_binaryReducedLength_inr_mul_of_fstIdx_ne
-- name    : MarshallHall.GeneralGrushko.binaryReducedLength_inr_mul_of_fstIdx_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:11:46.351789+00:00
-- url     : https://prove2.me/theorems/f8561b4e-0386-59fe-a4a1-cfb1a4399bbf
-- title:
--   General Grushko: binary Reduced Length inr mul of fst Idx ne
-- statement:
--   The General Grushko construction uses the binary Reduced Length inr mul of fst Idx ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L494-L501
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L494-L501

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedLength_inr_mul_of_fstIdx_ne (h : H) (x : G ∗ H)
    (hidx : (binaryReducedWord (G := G) (H := H) x).fstIdx ≠ some true)
    (hh : h ≠ 1) :
    binaryReducedLength (G := G) (H := H) (inr h * x) =
      binaryReducedLength x + 1 := by sorry
