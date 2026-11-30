-- Prove2me | Theorems.hex_f4.hex_1b.Thm_N4Code_r0_base_cases
-- name    : N4Code.r0_base_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:55.917942+00:00
-- url     : https://prove2.me/theorems/f41bdc32-b954-4388-9322-f7b304ab1189
-- title:
--   N4 Code: r0 base cases
-- statement:
--   The sorted triples with sum 3k (n = 3k residue) and spread ≤ 3: the two
--   ideals (k+1,k+1,k−2), (k+1,k,k−1), plus (k,k,k) and (k+2,k−1,k−1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7602-L7637
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7602-L7637

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r0_base_cases {A B C k : ℕ} (hk : 2 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + (k - 1)) (hsp : A - C ≤ 3) :
    (A = k ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k ∧ C = k - 1) ∨
      (A = k + 1 ∧ B = k + 1 ∧ C = k - 2) ∨ (A = k + 2 ∧ B = k - 1 ∧ C = k - 1) := by sorry
