-- Prove2me | Theorems.hex_e1.hex_e2.Thm_Komlos_sum_Icc_comp_tent_add_one
-- name    : Komlos.sum_Icc_comp_tent_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:31:08.724264+00:00
-- url     : https://prove2.me/theorems/e1e23930-393e-561d-9d61-fd916df06060
-- title:
--   Komlos: sum Icc comp tent add one
-- statement:
--   Passing from half-width `M` to `M + 1` raises the tent by `1` on `[-M, M]` and adds two zero
--   endpoints.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L69-L77
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L69-L77

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_Icc_comp_tent_add_one (M : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ Icc (-(M + 1 : ℤ)) (M + 1), f (tent (M + 1) j)
      = ∑ j ∈ Icc (-(M : ℤ)) M, f (tent M j + 1) := by sorry
