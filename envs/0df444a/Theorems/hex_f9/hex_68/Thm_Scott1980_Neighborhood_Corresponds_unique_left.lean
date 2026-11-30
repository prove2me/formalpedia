-- Prove2me | Theorems.hex_f9.hex_68.Thm_Scott1980_Neighborhood_Corresponds_unique_left
-- name    : Scott1980.Neighborhood.Corresponds.unique_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:26:56.663134+00:00
-- url     : https://prove2.me/theorems/f96818a8-9e5e-4bf4-934d-466da39de978
-- title:
--   Corresponds: unique left
-- statement:
--   The Corresponds construction uses the unique left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L304-L309
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L304-L309

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Corresponds.unique_left {X₁ X₂ : Set ℕ} {Y : Set (ℕ → Bool)}
    (h1 : Corresponds X₁ Y) (h2 : Corresponds X₂ Y) : X₁ = X₂ := by sorry
