-- Prove2me | Theorems.hex_fe.hex_d7.Thm_PvsNP_blockwise_hamming_dist_le
-- name    : PvsNP.blockwise_hamming_dist_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T02:52:53.919909+00:00
-- url     : https://prove2.me/theorems/fed777b7-d646-41ff-8465-cb5c597820d4
-- title:
--   Blockwise decoding increases Hamming distance by at most the block width
-- statement:
--   If each source coordinate independently determines a fixed block of output coordinates, the Hamming distance between two decoded words is at most the input Hamming distance multiplied by the common block width.
-- source:
--   Finite distortion estimate for the correlated-block Gap-MCSP construction.

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

theorem PvsNP.blockwise_hamming_dist_le {Index Offset Source Target : Type}
    [Fintype Index] [Fintype Offset] [DecidableEq Source] [DecidableEq Target]
    (decode : Index → Offset → Source → Target) (x y : Index → Source) :
    hammingDist (fun p : Index × Offset => decode p.1 p.2 (x p.1))
      (fun p : Index × Offset => decode p.1 p.2 (y p.1)) ≤
        hammingDist x y * Fintype.card Offset := by sorry
