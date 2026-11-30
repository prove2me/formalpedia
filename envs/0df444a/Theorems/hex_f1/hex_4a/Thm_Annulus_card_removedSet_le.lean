-- Prove2me | Theorems.hex_f1.hex_4a.Thm_Annulus_card_removedSet_le
-- name    : Annulus.card_removedSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:14.532707+00:00
-- url     : https://prove2.me/theorems/f14af977-62f7-4c75-a498-eb3066474e48
-- title:
--   Annulus: card removed Set le
-- statement:
--   The Annulus construction uses the card removed Set le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L93-L98
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L93-L98

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
open Classical

theorem Annulus.card_removedSet_le (pairs : Finset (ι × ι)) :
    (removedSet pairs).card ≤ 2 * pairs.card := by sorry
