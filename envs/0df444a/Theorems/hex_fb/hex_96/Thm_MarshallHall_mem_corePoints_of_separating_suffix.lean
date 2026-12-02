-- Prove2me | Theorems.hex_fb.hex_96.Thm_MarshallHall_mem_corePoints_of_separating_suffix
-- name    : MarshallHall.mem_corePoints_of_separating_suffix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:11.216257+00:00
-- url     : https://prove2.me/theorems/fb96db46-3665-5780-85ec-22d47141db12
-- title:
--   Marshall Hall: mem core Points of separating suffix
-- statement:
--   The Marshall Hall construction uses the mem core Points of separating suffix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L148-L153
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L148-L153

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]

theorem MarshallHall.mem_corePoints_of_separating_suffix [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g : FreeGroup α} {u : List (α × Bool)}
    (hu : u ∈ List.tails g.toWord) {x : FreeGroup α}
    (hx : x ∈ actionStates u) : x ∈ corePoints S g := by sorry
