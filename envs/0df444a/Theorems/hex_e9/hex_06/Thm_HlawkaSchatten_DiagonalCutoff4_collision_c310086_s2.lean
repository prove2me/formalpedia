-- Prove2me | Theorems.hex_e9.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310086_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c310086_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:59:35.442063+00:00
-- url     : https://prove2.me/theorems/e9065fec-1137-4f1d-8bdd-ef54254a65f6
-- title:
--   Hlawka collision chart 310087, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[35/8,71/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c310086_s2 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((28259/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(28259/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-37731/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-37731/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(74177/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(74177/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2407/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2407/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-43543/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-43543/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(35829/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(35829/100000 : ℝ)*X 1 2) := by sorry
