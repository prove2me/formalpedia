-- Prove2me | Theorems.hex_f2.hex_ac.Thm_Hadamard668_hammingInt_shift_reduced
-- name    : Hadamard668.hammingInt_shift_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:01:34.288305+00:00
-- url     : https://prove2.me/theorems/f2aca4ca-3161-4f1c-a472-77418618215b
-- title:
--   Hadamard668: hamming Int shift reduced
-- statement:
--   The Hadamard668 construction uses the hamming Int shift reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L31-L56
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L31-L56

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668

theorem Hadamard668.hammingInt_shift_reduced {xs ys : List ℤ}
    (hx : xs.length = n) (hy : ys.length = n)
    (hi : i ≤ n) (d1 d2 : Bool) :
    hammingInt (shiftList d1 i xs) (shiftList d2 j ys) =
      hammingInt xs (ys.rotate (relativeOffset d1 d2 n i j)) := by sorry
