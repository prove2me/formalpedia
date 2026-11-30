-- Prove2me | Theorems.hex_e4.hex_b0.Thm_Komlos_sum_gridF_sq
-- name    : Komlos.sum_gridF_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:22:04.622833+00:00
-- url     : https://prove2.me/theorems/e4b05768-341c-466b-89d1-7f51763d4a35
-- title:
--   Komlos: sum grid F sq
-- statement:
--   The Komlos construction uses the sum grid F sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L73-L77
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L73-L77

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_gridF_sq {N : ℕ} (hN : 0 < N) {K : Finset ℤ} (hK : Function.support (gridF N) ⊆ K) :
    ∑ j ∈ K, gridF N j ^ 2 = 1 := by sorry
