-- Prove2me | Theorems.hex_f2.hex_b9.Thm_Hadamard668_matrix668_row_dot
-- name    : Hadamard668.matrix668_row_dot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:55:54.761807+00:00
-- url     : https://prove2.me/theorems/f2b922b5-220f-4973-8509-aedd3168c2f5
-- title:
--   Hadamard668: matrix668 row dot
-- statement:
--   The Hadamard668 construction uses the matrix668 row dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L568-L574
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L568-L574

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.matrix668_row_dot {r s : Fin 668} :
    (∑ c : Fin 668, matrix668 r c * matrix668 s c) =
      intDot (rowOfIndex r.1) (rowOfIndex s.1) := by sorry
