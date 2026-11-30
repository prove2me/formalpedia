-- Prove2me | Theorems.hex_f5.hex_87.Thm_Hadamard668_base_shift_distance_eq_lookup
-- name    : Hadamard668.base_shift_distance_eq_lookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:44:58.525876+00:00
-- url     : https://prove2.me/theorems/f587b2fe-963d-46b6-96f5-ce2a8ee4d965
-- title:
--   Hadamard668: base shift distance eq lookup
-- statement:
--   The Hadamard668 construction uses the base shift distance eq lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L220-L253
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L220-L253

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.base_shift_distance_eq_lookup {a b q i j : Nat}
    (ha : a < 4) (hb : b < 4) (hq : q < 4)
    (hi : i < 166) :
    hammingInt (shiftList (directionBit a q) i (baseBlockList a q))
        (shiftList (directionBit b q) j (baseBlockList b q)) =
      baseLookupList a b q false
        (relativeOffset (directionBit a q) (directionBit b q) 166 i j) := by sorry
