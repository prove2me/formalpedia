-- Prove2me | Theorems.hex_f3.hex_7d.Thm_Komlos_IsColouring_abs_eq_one
-- name    : Komlos.IsColouring.abs_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:51:45.471084+00:00
-- url     : https://prove2.me/theorems/f37d21d1-9f83-530a-af4c-665fa62abc81
-- title:
--   Is Colouring: abs eq one
-- statement:
--   The Is Colouring construction uses the abs eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L39-L40
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L39-L40

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}

theorem Komlos.IsColouring.abs_eq_one {χ : n → ℝ} (hχ : IsColouring χ) (j : n) : |χ j| = 1 := by sorry
