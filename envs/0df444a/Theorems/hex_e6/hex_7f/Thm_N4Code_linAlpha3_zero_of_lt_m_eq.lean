-- Prove2me | Theorems.hex_e6.hex_7f.Thm_N4Code_linAlpha3_zero_of_lt_m_eq
-- name    : N4Code.linAlpha3_zero_of_lt_m_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:55.517613+00:00
-- url     : https://prove2.me/theorems/e67fe414-8350-5c0f-a5a7-c30368a0a3f6
-- title:
--   N4 Code: lin Alpha3 zero of lt m eq
-- statement:
--   α³(d+1) = 0 for `d+1 ≤ m` when `k = m` (equality case of case 3): the
--   `y t = true` half has `w3 = d+1−m ≤ 0`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4466-L4488
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4466-L4488

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha3_zero_of_lt_m_eq {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hd : d + 1 ≤ m) (hkm : k = m) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) = 0 := by sorry
