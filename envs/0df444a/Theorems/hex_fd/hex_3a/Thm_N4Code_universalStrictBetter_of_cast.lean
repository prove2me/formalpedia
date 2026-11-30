-- Prove2me | Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast
-- name    : N4Code.universalStrictBetter_of_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:33.812083+00:00
-- url     : https://prove2.me/theorems/fd3a7a26-87c0-4693-a5a3-2f9f38e20947
-- title:
--   N4 Code: universal Strict Better of cast
-- statement:
--   Transporting a strict comparison along an equal-length cast.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6506-L6512
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6506-L6512

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_of_cast {m n : ℕ} (h : m = n) {C D : Code m}
    (hCD : UniversalStrictBetter C D) :
    UniversalStrictBetter (cast (congrArg Code h) C) (cast (congrArg Code h) D) := by sorry
