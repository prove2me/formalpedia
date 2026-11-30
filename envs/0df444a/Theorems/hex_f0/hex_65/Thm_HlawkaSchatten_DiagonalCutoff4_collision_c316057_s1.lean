-- Prove2me | Theorems.hex_f0.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316057_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316057_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:14:59.211354+00:00
-- url     : https://prove2.me/theorems/f065d90e-732b-4e2f-bd65-2981a053ae80
-- title:
--   Hlawka collision chart 316058, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[19/4,77/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316057_s1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((15697/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15697/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(77849/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(77849/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(7733/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(7733/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((41747/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(41747/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(41689/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(41689/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(511/10000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(511/10000 : ℝ)*X 1 2) := by sorry
