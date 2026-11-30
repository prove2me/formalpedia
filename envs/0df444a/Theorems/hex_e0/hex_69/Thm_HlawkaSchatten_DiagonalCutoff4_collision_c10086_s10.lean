-- Prove2me | Theorems.hex_e0.hex_69.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10086_s10
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10086_s10
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:38:22.896373+00:00
-- url     : https://prove2.me/theorems/e0693243-cf07-4259-a114-638041d9f99d
-- title:
--   Hlawka collision chart 10087, bounded proof step 11
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10086_s10 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev9 : (0 : ℝ) ≤ ((94687/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(94687/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-9737/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-9737/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(95741/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(95741/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((9229/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9229/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-96323/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-96323/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(94667/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(94667/100000 : ℝ)*X 1 2) := by sorry
