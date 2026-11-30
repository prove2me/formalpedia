-- Prove2me | Theorems.hex_f9.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p004_positive87
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_positive87
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:19:42.081313+00:00
-- url     : https://prove2.me/theorems/f9b0d91f-485b-4c8e-b642-94f788f3baf7
-- title:
--   Hlawka positive chart 87, profile 4, has tails at most two fifths
-- statement:
--   For p in [33/8,133/32], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_positive87 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (distinctOrders 87) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
