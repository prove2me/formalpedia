-- Prove2me | Theorems.hex_e6.hex_73.Thm_N4Code_count_words_htrue_weights_1356_w3
-- name    : N4Code.count_words_htrue_weights_1356_w3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:19:04.041694+00:00
-- url     : https://prove2.me/theorems/e67371b8-c4a5-4cc3-a185-db84e58c5f9d
-- title:
--   N4 Code: count words htrue weights 1356 w3
-- statement:
--   Number of words with y_t = 1 and prescribed weights (w1, w3, w5, w6) on
--   the types 1, 3, 5, 6: C(|1|−1,w1−1)·C(|3|,w3)·C(|5|,w5)·C(|6|,w6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4997-L5291
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4997-L5291

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_words_htrue_weights_1356_w3 {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (t : Fin n) (hcol : C t = col1) (w1 w3 w5 w6 : ℕ) (hw1pos : 1 ≤ w1) :
    ((Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 1 y = w1 ∧ w_i C 3 y = w3 ∧
        w_i C 5 y = w5 ∧ w_i C 6 y = w6).card =
      Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 3) w3 *
        Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6 := by sorry
