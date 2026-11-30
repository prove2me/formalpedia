-- Prove2me | Theorems.hex_f9.hex_a7.Thm_N4Code_linAlpha5_zero_of_ge_n5m
-- name    : N4Code.linAlpha5_zero_of_ge_n5m
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:32.948621+00:00
-- url     : https://prove2.me/theorems/f9a7ef31-dab2-42b1-ae7f-6334324fd3e6
-- title:
--   N4 Code: lin Alpha5 zero of ge n5m
-- statement:
--   α⁵(d) = 0 for `d ≥ n5 + m` (eq. cli6: the `w̃₃` range is empty).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4406-L4428
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4406-L4428

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha5_zero_of_ge_n5m {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (_hn53 : n5 ≤ n3) (hd : n5 + m ≤ d) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d = 0 := by sorry
