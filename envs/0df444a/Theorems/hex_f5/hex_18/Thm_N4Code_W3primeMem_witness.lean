-- Prove2me | Theorems.hex_f5.hex_18.Thm_N4Code_W3primeMem_witness
-- name    : N4Code.W3primeMem_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:15:11.129504+00:00
-- url     : https://prove2.me/theorems/f5186333-b575-4379-9a9d-65d00a00379e
-- title:
--   N4 Code: W3prime Mem witness
-- statement:
--   The paper's `W3'` witness `(w3',w6') = ((|3|+|6|)/2, |6|/2)` lies in
--   `W3primeMem` when `|6| ≥ 2` and `d` is large enough (`eq:113` + threshold).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2327-L2349
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2327-L2349

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W3primeMem_witness {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (h6 : 2 ≤ count C 6) (hd : n + 1 ≤ count C 6 + 2 * d) :
    W3primeMem C d ((count C 3 + count C 6) / 2) (count C 6 / 2) := by sorry
