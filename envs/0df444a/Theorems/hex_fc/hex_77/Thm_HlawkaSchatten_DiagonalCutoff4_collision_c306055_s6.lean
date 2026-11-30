-- Prove2me | Theorems.hex_fc.hex_77.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306055_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306055_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:36:01.010812+00:00
-- url     : https://prove2.me/theorems/fc775c76-12ef-4ba7-846f-3b0ebdf0f47a
-- title:
--   Hlawka collision chart 306056, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306055_s6 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev5 : (0 : ℝ) ≤ ((1951/5000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1951/5000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39967/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(39967/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39931/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(39931/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4473/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4473/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(23167/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(23167/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11367/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11367/50000 : ℝ)*X 1 2) := by sorry
