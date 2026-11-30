-- Prove2me | Theorems.hex_fc.hex_5b.Thm_N4Code_alpha3_threshold_eq_W3Sum
-- name    : N4Code.alpha3_threshold_eq_W3Sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:41:18.699789+00:00
-- url     : https://prove2.me/theorems/fc5bb1ab-c256-4e84-afde-358ca629a590
-- title:
--   N4 Code: alpha3 threshold eq W3 Sum
-- statement:
--   Collapse the `w5` sum in the α³ B-part threshold form to the pre-reflection
--   2D `W3Sum`: `w5` is uniquely `w5ArgY3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1878-L1923
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1878-L1923

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha3_threshold_eq_W3Sum {n : ℕ} (C : Code n) (d : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1) :
    (∑ w3 ∈ Finset.Icc 0 (count C 3),
       ∑ w5 ∈ Finset.Icc 0 (count C 5),
         ∑ w6 ∈ Finset.Icc 0 (count C 6),
           if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then
             Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
               Nat.choose (count C 6) w6
           else 0)
    = W3Sum C d := by sorry
