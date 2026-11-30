-- Prove2me | Theorems.hex_f0.hex_ab.Thm_P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2
-- name    : P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:24:23.581495+00:00
-- url     : https://prove2.me/theorems/f0abe40d-1283-5218-b32f-17305c2b6fcc
-- title:
--   P2 M Scott1980 Neighborhood primrec Q Xcode 3c52982794e2: P2 M Scott1980 Neighborhood primrec Q Xcode 3c52982794e2
-- statement:
--   The P2 M Scott1980 Neighborhood primrec Q Xcode 3c52982794e2 construction uses the P2 M Scott1980 Neighborhood primrec Q Xcode 3c52982794e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L837-L839
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L837-L839

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2 {r : ℕ → ℕ} (hr : Nat.Primrec r) : Nat.Primrec (Q'Xcode r) := by sorry

alias «Scott1980».«Neighborhood».«primrec_Q'Xcode» := P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2
