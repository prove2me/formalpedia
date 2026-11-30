-- Prove2me | Theorems.hex_e1.hex_a6.Thm_Komlos_support_gridF_sub_subset_shiftBox
-- name    : Komlos.support_gridF_sub_subset_shiftBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:16:49.009571+00:00
-- url     : https://prove2.me/theorems/e1a6444d-69f7-4ad9-a40b-694e154a26fa
-- title:
--   Komlos: support grid F sub subset shift Box
-- statement:
--   The Komlos construction uses the support grid F sub subset shift Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L97-L102
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L97-L102

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.support_gridF_sub_subset_shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) (k : Fin d) :
    Function.support (fun j ↦ gridF N (j - h k)) ⊆ shiftBox N h := by sorry
