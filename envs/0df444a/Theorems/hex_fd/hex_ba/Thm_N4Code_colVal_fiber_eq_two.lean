-- Prove2me | Theorems.hex_fd.hex_ba.Thm_N4Code_colVal_fiber_eq_two
-- name    : N4Code.colVal_fiber_eq_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:41.21088+00:00
-- url     : https://prove2.me/theorems/fdba04c9-eebb-4e2f-882a-12182a4136f4
-- title:
--   N4 Code: col Val fiber eq two
-- statement:
--   The fiber of type i has exactly tu, tv when |i| = 2.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L774-L811
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L774-L811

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

theorem N4Code.colVal_fiber_eq_two {n : ℕ} {C : Code n} {i : ℕ} (tu tv : Fin n)
    (htu : colVal (C tu) = i) (htv : colVal (C tv) = i) (htne : tu ≠ tv)
    (h2 : count C i = 2) :
    ∀ u : Fin n, colVal (C u) = i → u = tu ∨ u = tv := by sorry
