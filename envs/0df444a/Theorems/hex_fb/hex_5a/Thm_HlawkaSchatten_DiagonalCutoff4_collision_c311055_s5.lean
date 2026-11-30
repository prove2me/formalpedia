-- Prove2me | Theorems.hex_fb.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311055_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c311055_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:06:59.140413+00:00
-- url     : https://prove2.me/theorems/fb5a34e2-b15c-4ab5-8720-45103c5ba348
-- title:
--   Hlawka collision chart 311056, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[71/16,9/2]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c311055_s5 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((21473/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21473/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5587/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5587/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1357/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1357/6250 : ℝ)*X 1 2)) : False := by sorry
