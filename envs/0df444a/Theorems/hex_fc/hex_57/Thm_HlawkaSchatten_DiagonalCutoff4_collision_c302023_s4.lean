-- Prove2me | Theorems.hex_fc.hex_57.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302023_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302023_s4
-- status  : Open
-- author  : @shivm
-- created : 2026-10-28T15:16:09.843839+00:00
-- url     : https://prove2.me/theorems/fc5790f7-8de7-4c9f-8d40-eb2563821abc
-- title:
--   Hlawka collision chart 302024, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[65/16,67/16]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302023_s4 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((157/625 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(157/625 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(1117/20000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(1117/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(30611/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(30611/100000 : ℝ)*X 1 2)) : False := by sorry
