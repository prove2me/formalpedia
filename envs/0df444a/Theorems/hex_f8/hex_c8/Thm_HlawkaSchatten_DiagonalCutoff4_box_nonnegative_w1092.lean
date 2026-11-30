-- Prove2me | Theorems.hex_f8.hex_c8.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1092
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1092
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:56:41.011542+00:00
-- url     : https://prove2.me/theorems/f8c80db0-1950-4e2d-b6aa-50958babfff7
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1092 (p : ℝ) (hpa : (2071/512 : ℝ) ≤ p) (hpb : p ≤ (8285/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(31113/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(2963/5000 : ℝ)
      else (39827/50000 : ℝ) ≤ X j i ∧ X j i ≤ (20753/25000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
