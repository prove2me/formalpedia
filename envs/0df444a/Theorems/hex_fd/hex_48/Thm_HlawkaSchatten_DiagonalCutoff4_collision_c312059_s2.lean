-- Prove2me | Theorems.hex_fd.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312059_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312059_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:22:39.577916+00:00
-- url     : https://prove2.me/theorems/fd48a900-b972-4654-9992-ffa01e5e8bd5
-- title:
--   Hlawka collision chart 312060, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312059_s2 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((8583/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8583/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(33487/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(33487/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(40441/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(40441/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((7413/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7413/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(29037/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(29037/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(1579/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(1579/20000 : ℝ)*X 1 2) := by sorry
