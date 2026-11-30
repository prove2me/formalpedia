-- Prove2me | Theorems.hex_ff.hex_72.Thm_Komlos_abs_step_le_one
-- name    : Komlos.abs_step_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:19:32.764055+00:00
-- url     : https://prove2.me/theorems/ff72a38a-42aa-4a10-a816-991f4a9e7e3a
-- title:
--   Komlos: abs step le one
-- statement:
--   The Komlos construction uses the abs step le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L103-L104
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L103-L104

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.abs_step_le_one (M : ℕ) (j : ℤ) : |step M j| ≤ 1 := by sorry
