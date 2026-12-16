-- Prove2me | Theorems.hex_f6.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:59:25.70842+00:00
-- url     : https://prove2.me/theorems/f6b1deef-dd55-5d43-b2cd-359a6093f53d
-- title:
--   Richstein upper group 01, remaining blocks 50010220–50059499
-- statement:
--   For each block index $50{,}010{,}220 \le b < 50{,}059{,}500$ and each even $n$ in that block inside the published verification range, there is a prime $2 \le p \le 5569$ and a survivor $q$ of the same segmented sieve as in upper group 01 with $n=p+q$.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper`.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder (b : Nat) (hb : b < 400000001)
    (hlo : 50010220 <= b) (hhi : b < 50059500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
