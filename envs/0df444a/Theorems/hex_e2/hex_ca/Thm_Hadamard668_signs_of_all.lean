-- Prove2me | Theorems.hex_e2.hex_ca.Thm_Hadamard668_signs_of_all
-- name    : Hadamard668.signs_of_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:22:20.951136+00:00
-- url     : https://prove2.me/theorems/e2cabc39-cd62-503a-82d5-a3e7621076a3
-- title:
--   Hadamard668: signs of all
-- statement:
--   The Hadamard668 construction uses the signs of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L172-L176
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L172-L176

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.signs_of_all {xs : List ℤ}
    (h : xs.all signOK = true) : ∀ x ∈ xs, x = -1 ∨ x = 1 := by sorry
