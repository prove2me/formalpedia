-- Prove2me | Theorems.hex_f8.hex_27.Thm_N4Code_universalEqual_of_alpha_eq
-- name    : N4Code.universalEqual_of_alpha_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:19:50.596662+00:00
-- url     : https://prove2.me/theorems/f827c74a-f9b3-41a5-bc6c-bce5bc7ff9a0
-- title:
--   N4 Code: universal Equal of alpha eq
-- statement:
--   Equal distance distributions give equal `λ` at every crossover probability.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L725-L771
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L725-L771

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.universalEqual_of_alpha_eq {n : ℕ} {C D : Code n}
    (h : ∀ d ∈ Finset.Icc 0 n, alpha C d = alpha D d) :
    UniversalEqual C D := by sorry
