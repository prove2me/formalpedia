-- Prove2me | Theorems.hex_e2.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310049_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c310049_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:56:28.195456+00:00
-- url     : https://prove2.me/theorems/e220e809-f60f-46b8-a498-ef24fe9bdb62
-- title:
--   Hlawka collision chart 310050, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[35/8,9/2]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c310049_s1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((81317/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81317/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20331/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(20331/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(20549/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(20549/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1609/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1609/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51489/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51489/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3229/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3229/50000 : ℝ)*X 1 2) := by sorry
