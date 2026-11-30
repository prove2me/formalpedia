-- Prove2me | Theorems.hex_f8.hex_4a.Thm_Scott1980_Neighborhood_deltaPair_snd_eq_true_iff
-- name    : Scott1980.Neighborhood.deltaPair_snd_eq_true_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:15:47.112506+00:00
-- url     : https://prove2.me/theorems/f84ac3c9-5198-5a7b-ab4f-86636d476541
-- title:
--   Neighborhood: delta Pair snd eq true iff
-- statement:
--   The Neighborhood construction uses the delta Pair snd eq true iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1310-L1311
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1310-L1311

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718

theorem Scott1980.Neighborhood.deltaPair_snd_eq_true_iff (k i : ℕ) : (deltaPair k i).2 = true ↔ (k / 4 ^ i / 2) % 2 = 1 := by sorry
