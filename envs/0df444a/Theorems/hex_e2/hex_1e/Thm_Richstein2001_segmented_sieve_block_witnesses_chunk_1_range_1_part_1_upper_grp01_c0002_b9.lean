-- Prove2me | Theorems.hex_e2.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0002_b9
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0002_b9
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T06:10:12.538839+00:00
-- url     : https://prove2.me/theorems/e21e626d-564c-4887-8a3a-b0ea4f1a3257
-- title:
--   Segmented sieve witnesses, block 50010019 only (grp01 c0002 block 9)
-- statement:
--   One-block slice for million-block $50010019$.
-- source:
--   J. Richstein, Math. Comp. 70 (2001), 1745-1749, Section 2; micro-chunk of upper_grp01.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0002_b9 (b : Nat) (hb : b < 400000001)
    (hlo : 50010019 <= b) (hhi : b < 50010020) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
