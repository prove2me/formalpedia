-- Prove2me | Theorems.hex_f9.hex_b7.Thm_MacMahon_eq_two_of_le_of_sum
-- name    : MacMahon.eq_two_of_le_of_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:58:18.975809+00:00
-- url     : https://prove2.me/theorems/f9b782ad-eb92-5cf3-89d3-9ea3e591e58f
-- title:
--   Mac Mahon: eq two of le of sum
-- statement:
--   If a finite sum attains the sum of pointwise upper bounds, all bounds are tight.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L61-L65
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L61-L65

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.eq_two_of_le_of_sum (f : Label → ℕ) (hb : ∀ i, f i ≤ 2)
    (hs : ∑ i, f i = 12) : ∀ i, f i = 2 := by sorry
