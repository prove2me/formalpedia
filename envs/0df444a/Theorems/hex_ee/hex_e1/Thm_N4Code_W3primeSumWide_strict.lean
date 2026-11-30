-- Prove2me | Theorems.hex_ee.hex_e1.Thm_N4Code_W3primeSumWide_strict
-- name    : N4Code.W3primeSumWide_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:16:40.055921+00:00
-- url     : https://prove2.me/theorems/eee101e9-a4d3-4f43-888d-0d0832952433
-- title:
--   N4 Code: W3prime Sum Wide strict
-- statement:
--   The witness lies strictly outside the narrow `w3 ≤ |3|` range, so the wide
--   W3' sum is strictly larger than the narrow one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2457-L2564
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2457-L2564

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W3primeSumWide_strict {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (h35 : count C 3 ≤ count C 5)
    (hlt : count C 3 < count C 6) (h6 : 2 ≤ count C 6)
    (hd : n + 1 ≤ count C 6 + 2 * d) :
    W3primeSum C d < W3primeSumWide C d := by sorry
