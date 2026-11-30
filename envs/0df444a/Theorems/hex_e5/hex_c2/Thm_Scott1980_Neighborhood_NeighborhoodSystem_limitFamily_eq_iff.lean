-- Prove2me | Theorems.hex_e5.hex_c2.Thm_Scott1980_Neighborhood_NeighborhoodSystem_limitFamily_eq_iff
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.limitFamily_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:43.507418+00:00
-- url     : https://prove2.me/theorems/e5c2db6e-6793-5478-9768-d89595509ea8
-- title:
--   Neighborhood System: limit Family eq iff
-- statement:
--   **Factoid 1.5b (Scott 1981, PRG-19).** "It is easy to prove that … the two families are
--   *equal* if and only if the sequences are *equivalent*." Given that every term of each sequence
--   is a neighbourhood, the limit families coincide exactly when the sequences are equivalent.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L313-L336
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L313-L336

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.limitFamily_eq_iff (X Y : ℕ → Set α)
    (hX : ∀ n, V.mem (X n)) (hY : ∀ m, V.mem (Y m)) :
    V.limitFamily X = V.limitFamily Y ↔ SeqEquiv X Y := by sorry
