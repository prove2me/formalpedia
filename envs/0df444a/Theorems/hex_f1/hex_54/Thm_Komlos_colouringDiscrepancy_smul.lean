-- Prove2me | Theorems.hex_f1.hex_54.Thm_Komlos_colouringDiscrepancy_smul
-- name    : Komlos.colouringDiscrepancy_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:57:07.55788+00:00
-- url     : https://prove2.me/theorems/f154d62d-43f5-438c-89df-e556c8dd5fad
-- title:
--   Komlos: colouring Discrepancy smul
-- statement:
--   The Komlos construction uses the colouring Discrepancy smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L84-L86
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L84-L86

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]

theorem Komlos.colouringDiscrepancy_smul (c : ℝ) (A : Matrix m n ℝ) (χ : n → ℝ) :
    colouringDiscrepancy (c • A) χ = |c| * colouringDiscrepancy A χ := by sorry
