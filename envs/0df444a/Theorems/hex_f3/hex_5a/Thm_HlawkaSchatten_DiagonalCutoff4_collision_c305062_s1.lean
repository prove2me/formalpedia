-- Prove2me | Theorems.hex_f3.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c305062_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c305062_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:57:38.263766+00:00
-- url     : https://prove2.me/theorems/f35a6f18-bfc4-4b3b-8c6b-a1a2b22aeebd
-- title:
--   Hlawka collision chart 305063, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[133/32,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c305062_s1 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((96383/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(96383/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9533/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(9533/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-42207/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-42207/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((11213/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11213/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44617/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44617/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-37073/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-37073/50000 : ℝ)*X 1 2) := by sorry
