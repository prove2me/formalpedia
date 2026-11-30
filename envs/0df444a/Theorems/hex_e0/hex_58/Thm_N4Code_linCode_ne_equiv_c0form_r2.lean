-- Prove2me | Theorems.hex_e0.hex_58.Thm_N4Code_linCode_ne_equiv_c0form_r2
-- name    : N4Code.linCode_ne_equiv_c0form_r2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:52.289394+00:00
-- url     : https://prove2.me/theorems/e058c0cb-9227-5cf4-ba21-6af9b0188956
-- title:
--   N4 Code: lin Code ne equiv c0form r2
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd is not equivalent to the
--   canonical optimal code C(k,k,k−1) for n = 3k−1 (k ≥ 2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L454-L479
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L454-L479

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_c0form_r2 {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + k + (k - 1) = n)
    (hb : Odd b) (hc : Odd c) (hk : 2 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode k k (k - 1) hsumk) := by sorry
