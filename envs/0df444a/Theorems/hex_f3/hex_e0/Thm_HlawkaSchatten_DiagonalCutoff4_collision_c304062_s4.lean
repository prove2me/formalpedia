-- Prove2me | Theorems.hex_f3.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304062_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304062_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:35:27.477927+00:00
-- url     : https://prove2.me/theorems/f3e07dc8-d439-44a0-a8f7-1324d5e63f88
-- title:
--   Hlawka collision chart 304063, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304062_s4 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((2346/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2346/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75139/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75139/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-28669/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-28669/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((27493/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(27493/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55371/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(55371/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-9447/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-9447/25000 : ℝ)*X 1 2) := by sorry
