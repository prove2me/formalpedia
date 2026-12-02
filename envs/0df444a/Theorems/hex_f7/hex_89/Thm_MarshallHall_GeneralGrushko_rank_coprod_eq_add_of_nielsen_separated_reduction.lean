-- Prove2me | Theorems.hex_f7.hex_89.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add_of_nielsen_separated_reduction
-- name    : MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_nielsen_separated_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:57:15.311737+00:00
-- url     : https://prove2.me/theorems/f789a436-81ab-5716-a9fc-8fc34893d3fc
-- title:
--   General Grushko: rank coprod eq add of nielsen separated reduction
-- statement:
--   Rank additivity follows from the stronger Nielsen-equivalence form of
--   generator reduction.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L394-L399
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L394-L399

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko

theorem MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_nielsen_separated_reduction
    [Group.FG G] [Group.FG H]
    (hred : HasNielsenSeparatedReduction (G := G) (H := H)) :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry
