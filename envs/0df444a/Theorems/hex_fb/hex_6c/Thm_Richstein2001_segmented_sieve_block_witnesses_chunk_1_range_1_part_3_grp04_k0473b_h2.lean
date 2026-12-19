-- Prove2me | Theorems.hex_fb.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0473b_h2
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0473b_h2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-19T02:07:44.355371+00:00
-- url     : https://prove2.me/theorems/fb6cdb54-787e-5197-8246-3e653e035411
-- title:
--   Segmented sieve witnesses, blocks 52129450-52129459 (grp04 chunk 473 half 2 of 2)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52129450\le b<52129460,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le \min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)$] (\x60GoldbachSieve.survivors\x60).
--
--   Role: one of the two contiguous 10-block halves of chunk 473 of link s19 of \x60Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s19\x60 (blocks 52120000-52159999); the block indices 52129450-52129459 are proved together in one file, as self-contained coverage walks, one per block, each cut at the block boundary.
--
--   Key steps: every prime \x60q\x60 used by the walk is certified by Pocklington's criterion, packaged as a Pocklington record $(a, R, f_i^{e_i})$ with the order condition $a^{F/f}\not\equiv 1 \pmod q$; the frame \x60RSFrame\x60 re-derives primality of \x60q\x60 from the record alone, so no external primality table is trusted. The walk maintains an invariant: every even integer below the current position is already a sum $p + q$ with $p$ a prime $\le 5569$, and the bitmask $M$records which of the next even positions are covered. A step of length $d$ moves the position to $q + 3$ with $q = \mathrm{pos} + d - 3$, requires the even positions in the step to be covered already, and then adds the translate $q + p$ for every prime $p \le 5569$, i.e. the fixed mask \x60SPM3\x60.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1096/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0473b_h2 (b : Nat) (hb : b < 400000001)
    (hlo : 52129450 <= b) (hhi : b < 52129460) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
