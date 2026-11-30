-- Prove2me | Theorems.hex_ff.hex_2c.Thm_N4Code_w5ArgY3_mem_Icc
-- name    : N4Code.w5ArgY3_mem_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:33.588324+00:00
-- url     : https://prove2.me/theorems/ff2cb7ea-13af-5624-9057-707b2bccfa5e
-- title:
--   N4 Code: w5 Arg Y3 mem Icc
-- statement:
--   `w5ArgY3 C w3` is a valid weight under `|3| ≤ |5|` and `w3 ≤ |3|`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1417-L1429
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1417-L1429

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5ArgY3_mem_Icc {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) :
    w5ArgY3 C w3 ∈ Finset.Icc 0 (count C 5) := by sorry
