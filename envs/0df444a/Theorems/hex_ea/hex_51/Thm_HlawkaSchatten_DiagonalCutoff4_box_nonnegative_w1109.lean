-- Prove2me | Theorems.hex_ea.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1109
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1109
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:03:41.611761+00:00
-- url     : https://prove2.me/theorems/ea512b5a-e26b-4049-b8b4-ea85ff129331
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1109 (p : ℝ) (hpa : (8301/2048 : ℝ) ≤ p) (hpb : p ≤ (4151/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(15557/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59273/100000 : ℝ)
      else (79707/100000 : ℝ) ≤ X j i ∧ X j i ≤ (1661/2000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
