-- Prove2me | Theorems.hex_e0.hex_6a.Thm_N4Code_choose_product_inequality_core
-- name    : N4Code.choose_product_inequality_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:40.125178+00:00
-- url     : https://prove2.me/theorems/e06a749d-201c-51ce-ab7a-4448f0480b04
-- title:
--   N4 Code: choose product inequality core
-- statement:
--   Core comparison: the binomial product with the larger defect on the larger
--   `n` is strictly larger (paper `lemma:cli1` (Lemma 28), canonical case: v1 > v2 ≥ 0).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5079-L5201
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5079-L5201

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.choose_product_inequality_core (n1 n2 a b c d : ℕ)
    (hpar : Even n1 ↔ Even n2) (hlt : n1 > n2) (hac : a > c)
    (hbd : d = b + (a - c)) (hcb : c = b + (n1 - n2) / 2)
    (ha1 : a ≤ n1) (hc1 : c ≤ n1) (hb2 : b ≤ n2) (hd2 : d ≤ n2)
    (hbq : (n2 : ℚ) / 2 ≤ b) :
    Nat.choose n1 a * Nat.choose n2 b > Nat.choose n1 c * Nat.choose n2 d := by sorry
