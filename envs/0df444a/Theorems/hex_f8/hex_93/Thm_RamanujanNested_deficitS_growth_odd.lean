-- Prove2me | Theorems.hex_f8.hex_93.Thm_RamanujanNested_deficitS_growth_odd
-- name    : RamanujanNested.deficitS_growth_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:20.290611+00:00
-- url     : https://prove2.me/theorems/f89384a7-5a69-5201-ade6-292b81eca98a
-- title:
--   Ramanujan Nested: deficit S growth odd
-- statement:
--   **The key global growth bound, odd `n`.** Same factorization argument as
--   `deficitS_growth_even`, but `altSum n N * (N+1) = N^n + 1` (not `N^n - 1`)
--   picks up an extra `shrinkFactor n N = (N^n-1)/(N^n+1)` relative to the clean
--   ratio.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L673-L743
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L673-L743

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.deficitS_growth_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N : ℝ} (hN : 2 ≤ N) :
    deficitS n N * (N + 1) * shrinkFactor n N ≤ deficitS n (N + 1) * (N - 1) := by sorry
