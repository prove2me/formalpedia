-- Prove2me | Theorems.hex_fe.hex_bc.Thm_Scott1980_Neighborhood_Exercise514_Fun_Graph
-- name    : Scott1980.Neighborhood.Exercise514.Fun_Graph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:14.53112+00:00
-- url     : https://prove2.me/theorems/febcba54-f1db-587f-89a2-87474e8166d8
-- title:
--   Exercise514: Fun Graph
-- statement:
--   **`fun ∘ graph = λf.f`** for continuous `f`: `Fun (Graph f) x = f x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L156-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L156-L168

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.Fun_Graph {f : Set ℕ → Set ℕ} (hf : IsApprox f) (x : Set ℕ) :
    Fun (Graph f) x = f x := by sorry
