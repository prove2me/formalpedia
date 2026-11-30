-- Prove2me | Theorems.hex_e6.hex_1f.Thm_Komlos_overlap_tr
-- name    : Komlos.overlap_tr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:11:54.302253+00:00
-- url     : https://prove2.me/theorems/e61f1088-ba22-4f33-96ad-4cbe82179170
-- title:
--   Komlos: overlap tr
-- statement:
--   The Komlos construction uses the overlap tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L52-L54
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L52-L54

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.overlap_tr [AddCommGroup E] (u : E) (P Q : E →₀ ℝ) :
    overlap (tr u P) (tr u Q) = overlap P Q := by sorry
