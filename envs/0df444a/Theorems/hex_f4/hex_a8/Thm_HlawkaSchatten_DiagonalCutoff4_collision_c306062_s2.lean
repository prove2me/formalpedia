-- Prove2me | Theorems.hex_f4.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306062_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306062_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:38:48.131828+00:00
-- url     : https://prove2.me/theorems/f4a8ea03-ea25-4bd6-8dd1-cd47a32d5ab9
-- title:
--   Hlawka collision chart 306063, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306062_s2 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((86979/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(86979/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86569/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(86569/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-35827/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-35827/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((9443/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9443/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75537/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75537/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-29307/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-29307/50000 : ℝ)*X 1 2) := by sorry
