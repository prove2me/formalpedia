-- Prove2me | Theorems.hex_f6.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301036_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301036_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:23:34.934058+00:00
-- url     : https://prove2.me/theorems/f60096c1-bc58-4cea-aef2-1277890a7de2
-- title:
--   Hlawka collision chart 301037, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301036_s0 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]]) : (0 : ℝ) ≤ ((15639/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15639/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-42771/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-42771/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-89263/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-89263/100000 : ℝ)*X 1 2) := by sorry
