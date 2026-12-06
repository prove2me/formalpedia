-- Prove2me | Theorems.hex_e3.hex_d8.Thm_PvsNP_oracle_exact_witness_preserves_short_and_locked_queries
-- name    : PvsNP.oracle_exact_witness_preserves_short_and_locked_queries
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:16.99677+00:00
-- url     : https://prove2.me/theorems/e3d87621-0759-5b0f-82be-5ed5300f57c0
-- title:
--   An exact oracle witness can preserve short and locked queries
-- statement:
--   Consider an all-zero finite block of Boolean oracle addresses. Every address of the block has rank above a cutoff, and the block has more addresses than there are locked query answers. Given a bit b, the oracle can be changed to have exactly b positive answers in the block. Its answers outside the block, on locked addresses, and at all ranks up to the cutoff agree with the original oracle.
--
--   The two protected sets can overlap. The locked transcript may also contain addresses of arbitrarily high rank.
-- source:
--   An oracle separates the sparse speedup from the full native frontier, section Finite extensions, recorded-diagonal-exp-ue-oracle-distinction.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.oracle_exact_witness_preserves_short_and_locked_queries {Address : Type*} [DecidableEq Address]
    (block locked : Finset Address) (rank : Address → ℕ) (cutoff : ℕ)
    (oracle : Address → Bool) (answer : Bool)
    (long : ∀ a ∈ block, cutoff < rank a)
    (emptyBlock : ∀ a ∈ block, oracle a = false)
    (capacity : locked.card < block.card) :
    ∃ next : Address → Bool,
      (∀ a, oracle a = next a ∨ a ∈ block) ∧
      (∀ a ∈ locked, oracle a = next a) ∧
      (∀ a, rank a ≤ cutoff → oracle a = next a) ∧
      (block.filter (fun a => next a = true)).card = answer.toNat := by sorry
