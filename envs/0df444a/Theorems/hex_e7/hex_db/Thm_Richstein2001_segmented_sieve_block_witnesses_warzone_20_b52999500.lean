-- Prove2me | Theorems.hex_e7.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999500
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999500
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T16:43:44.462558+00:00
-- url     : https://prove2.me/theorems/e7db4b7f-758c-56be-9088-3da5f48cbeb9
-- title:
--   Richstein 2001 segmented sieve block witnesses, warzone 20, block b=52999500
-- statement:
--   For the block index $b = 52999500$, every even integer $n$ in $[b\cdot 10^6,(b+1)\cdot 10^6)$ is $p+q$ with $p\le 5569$ prime and $q$ a sieve survivor.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_20_b52999500
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999500 <= b) (hhi : b < 52999501) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by sorry
end Richstein2001
