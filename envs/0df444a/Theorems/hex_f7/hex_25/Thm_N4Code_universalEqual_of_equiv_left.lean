-- Prove2me | Theorems.hex_f7.hex_25.Thm_N4Code_universalEqual_of_equiv_left
-- name    : N4Code.universalEqual_of_equiv_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:54.963457+00:00
-- url     : https://prove2.me/theorems/f725ba3f-9d0e-590a-9497-9d36cb003622
-- title:
--   N4 Code: universal Equal of equiv left
-- statement:
--   Equal universal performance transfers along an equivalence of the first
--   code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5966-L5971
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5966-L5971

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_of_equiv_left {n : ℕ} {C D R : Code n} (hRD : Equivalent R D)
    (h : UniversalEqual R C) : UniversalEqual D C := by sorry
