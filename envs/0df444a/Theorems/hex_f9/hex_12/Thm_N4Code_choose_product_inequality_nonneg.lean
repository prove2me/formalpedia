-- Prove2me | Theorems.hex_f9.hex_12.Thm_N4Code_choose_product_inequality_nonneg
-- name    : N4Code.choose_product_inequality_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:42.516796+00:00
-- url     : https://prove2.me/theorems/f9126b03-f381-5c88-b733-96d4280cf960
-- title:
--   N4 Code: choose product inequality nonneg
-- statement:
--   `lemma:cli1` (Lemma 28) for nonnegative defects v1 ≥ v2 ≥ 0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5204-L5280
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5204-L5280

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.choose_product_inequality_nonneg (n1 n2 : ℕ) (v1 v2 : ℚ) (a b c d : ℕ)
    (hlt : n1 > n2) (_hpos : 0 < n2) (hpar : Even n1 ↔ Even n2)
    (hbound : (n2 : ℚ) / 2 ≥ |v1|) (hord : |v1| > |v2|)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (ha : (n1 : ℚ) / 2 + v1 = a) (hb : (n2 : ℚ) / 2 + v2 = b)
    (hc : (n1 : ℚ) / 2 + v2 = c) (hd : (n2 : ℚ) / 2 + v1 = d) :
    Nat.choose n1 a * Nat.choose n2 b > Nat.choose n1 c * Nat.choose n2 d := by sorry
