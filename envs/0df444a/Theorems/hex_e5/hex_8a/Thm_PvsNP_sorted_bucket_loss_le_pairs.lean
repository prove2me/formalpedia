-- Prove2me | Theorems.hex_e5.hex_8a.Thm_PvsNP_sorted_bucket_loss_le_pairs
-- name    : PvsNP.sorted_bucket_loss_le_pairs
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:33:56.338291+00:00
-- url     : https://prove2.me/theorems/e58a57d7-ccf1-47bd-8d53-71f9b4eed724
-- title:
--   The loss of distinct sample buckets is bounded by colliding pairs
-- statement:
--   Assign each index to a bucket. The total number of indices less the number of used buckets is at most the number of pairs of distinct indices in the same bucket counted in increasing order.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.sorted_bucket_loss_le_pairs {Bucket : Type} [DecidableEq Bucket]
    (size : ℕ) (bucket : Fin size → Bucket) :
    size - ((Finset.univ : Finset (Fin size)).image bucket).card ≤
      ((Finset.univ : Finset (Fin size × Fin size)).filter
        (fun p => p.1 < p.2 ∧ bucket p.1 = bucket p.2)).card := by sorry
