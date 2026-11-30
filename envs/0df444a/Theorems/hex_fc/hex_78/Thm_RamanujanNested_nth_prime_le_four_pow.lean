-- Prove2me | Theorems.hex_fc.hex_78.Thm_RamanujanNested_nth_prime_le_four_pow
-- name    : RamanujanNested.nth_prime_le_four_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:59.190608+00:00
-- url     : https://prove2.me/theorems/fc78f089-4683-4cb9-9d80-b05f82379afd
-- title:
--   Ramanujan Nested: nth prime le four pow
-- statement:
--   The `n`-th prime (Mathlib's `Nat.nth Nat.Prime`, 0-indexed: `nth Prime 0 = 2`)
--   is at most `4^(n+1)`. Proved by induction using Bertrand's postulate: each
--   prime is less than twice the previous one, and `2 * 4^(n+1) ≤ 4^(n+2)` with
--   room to spare.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L60-L84
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L60-L84

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.nth_prime_le_four_pow : ∀ n : ℕ, Nat.nth Nat.Prime n ≤ 4 ^ (n + 1) := by sorry
