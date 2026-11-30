-- Prove2me | Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
-- name    : Komlos.gridF_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:40.339198+00:00
-- url     : https://prove2.me/theorems/fd9c4146-845c-55aa-b2ef-6d4ebfb2dcb3
-- title:
--   Komlos: grid F neg
-- statement:
--   The Komlos construction uses the grid F neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L45-L45
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L45-L45

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.gridF_neg (N : ℕ) (j : ℤ) : gridF N (-j) = gridF N j := by sorry
