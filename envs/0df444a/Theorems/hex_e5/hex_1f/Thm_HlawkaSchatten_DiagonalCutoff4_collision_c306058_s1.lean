-- Prove2me | Theorems.hex_e5.hex_1f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306058_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306058_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:36:49.789992+00:00
-- url     : https://prove2.me/theorems/e51f0a4f-f939-49a0-9b8e-268f2b332753
-- title:
--   Hlawka collision chart 306059, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306058_s1 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((48019/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48019/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4413/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4413/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-16949/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-16949/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((86039/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(86039/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(77493/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(77493/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-66349/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-66349/100000 : ℝ)*X 1 2) := by sorry
