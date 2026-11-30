-- Prove2me | Theorems.hex_e7.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312036_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312036_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:18:44.043542+00:00
-- url     : https://prove2.me/theorems/e79e0d44-a395-4b32-b984-091ce113f702
-- title:
--   Hlawka collision chart 312037, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[9/2,37/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312036_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((197/400 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(197/400 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-38079/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-38079/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-79117/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-79117/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((7463/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7463/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-9959/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-9959/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-40099/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-40099/100000 : ℝ)*X 1 2) := by sorry
