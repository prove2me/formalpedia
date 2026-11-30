-- Prove2me | Theorems.hex_e4.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p006_b034
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p006_b034
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:34:39.970337+00:00
-- url     : https://prove2.me/theorems/e4dd7fbf-e6a4-4bb3-b2b7-fb5c0cceefac
-- title:
--   Hlawka distinct profile 6, finite certificate block 35
-- statement:
--   For p in [67/16,135/32], the canonical charts whose indices lie in [77,79) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p006_b034 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (c : Fin 88) (hlo : 77 ≤ c.val) (hhi : c.val < 79)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
