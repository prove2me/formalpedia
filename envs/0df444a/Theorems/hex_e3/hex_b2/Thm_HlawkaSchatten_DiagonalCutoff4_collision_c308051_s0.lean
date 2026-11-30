-- Prove2me | Theorems.hex_e3.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308051_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308051_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:22:05.73436+00:00
-- url     : https://prove2.me/theorems/e3b28e4e-068a-4341-bd72-56661a821f21
-- title:
--   Hlawka collision chart 308052, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[17/4,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308051_s0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, true]]) : (0 : ℝ) ≤ ((85617/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(85617/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2648/3125 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2648/3125 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(46901/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(46901/100000 : ℝ)*X 1 2) := by sorry
