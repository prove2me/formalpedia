-- Prove2me | Theorems.hex_dc.hex_d9.Thm_N4Code_classIII_not_optimal
-- name    : N4Code.classIII_not_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:51.412185+00:00
-- url     : https://prove2.me/theorems/dcd9dfc7-f518-4722-8864-49c69507529f
-- title:
--   N4 Code: class III not optimal
-- statement:
--   The N4 Code construction uses the class III not optimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1121-L1339
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1121-L1339

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classIII_not_optimal {n : ℕ} (hn : 3 < n) {C : Code n} (h : ClassIII C)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) : False := by sorry
