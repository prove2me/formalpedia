-- Prove2me | Theorems.hex_f9.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c326061_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c326061_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:55:42.178235+00:00
-- url     : https://prove2.me/theorems/f947ca1f-137f-4a6f-85bd-4a93cadd2fb1
-- title:
--   Hlawka collision chart 326062, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[87/16,89/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c326061_s1 (p : ℝ) (hpa : (87/16 : ℝ) ≤ p) (hpb : p ≤ (89/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41253/20000 : ℝ) (163929/100000 : ℝ) (10213/12500 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((8289/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8289/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(65707/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(65707/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7599/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(7599/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((29077/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(29077/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(35677/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(35677/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(32321/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(32321/100000 : ℝ)*X 1 2) := by sorry
