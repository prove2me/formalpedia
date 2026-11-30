-- Prove2me | Theorems.hex_e6.hex_96.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304050_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304050_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:30:43.225403+00:00
-- url     : https://prove2.me/theorems/e696cfb4-25e3-4158-a857-113801c61cfa
-- title:
--   Hlawka collision chart 304051, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[33/8,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304050_s0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, false]]) : (0 : ℝ) ≤ ((24259/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(24259/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11169/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(11169/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-87057/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-87057/100000 : ℝ)*X 1 2) := by sorry
