-- Prove2me | Theorems.hex_fc.hex_5a.Thm_GrushkoNeumann_rank_freeProduct_eq_add
-- name    : GrushkoNeumann.rank_freeProduct_eq_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:37:12.642949+00:00
-- url     : https://prove2.me/theorems/fc5aa196-d098-5b32-b986-0eca9c16e969
-- title:
--   Grushko Neumann: rank free Product eq add
-- statement:
--   The rank of a free product of two finitely generated groups is additive.
--
--   The implementation proceeds through a finite labelled-graph reduction.  A
--   minimal null path is handled by a source unfold, a subsequent safe fold, and
--   an explicit monochromatic-vertex contraction; strong induction on the finite
--   vertex set then gives the separated-generator lower bound.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/GrushkoNeumann.lean#L25-L28
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/GrushkoNeumann.lean#L25-L28

import Definitions.hex_8b.hex_d5.Def_MarshallHall
import Definitions.hex_81.hex_0b.Def_GrushkoNeumann
import Theorems.hex_8c.hex_45.Thm_MarshallHall_rank_freeProduct_eq_add

set_option autoImplicit true
open Monoid.Coprod
universe u
open GrushkoNeumann

theorem GrushkoNeumann.rank_freeProduct_eq_add {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry
