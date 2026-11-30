-- Prove2me | Theorems.hex_ea.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310053_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c310053_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:56:40.005994+00:00
-- url     : https://prove2.me/theorems/eac4c749-eeb8-4f5b-86c2-15ef86897922
-- title:
--   Hlawka collision chart 310054, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[35/8,71/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c310053_s1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((87631/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(87631/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8851/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8851/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(87707/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(87707/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((72437/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(72437/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1533/2000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1533/2000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3023/4000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3023/4000 : ℝ)*X 1 2) := by sorry
