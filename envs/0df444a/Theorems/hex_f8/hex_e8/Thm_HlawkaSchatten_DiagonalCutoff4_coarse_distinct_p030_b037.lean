-- Prove2me | Theorems.hex_f8.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p030_b037
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p030_b037
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:06:14.451376+00:00
-- url     : https://prove2.me/theorems/f8e839f8-7990-4df2-b903-e921c77da366
-- title:
--   Hlawka distinct profile 30, finite certificate block 38
-- statement:
--   For p in [95/16,6], the canonical charts whose indices lie in [74,76) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p030_b037 (p : ℝ) (hpa : (95/16 : ℝ) ≤ p) (hpb : p ≤ (6 : ℝ))
    (c : Fin 88) (hlo : 74 ≤ c.val) (hhi : c.val < 76)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (227753/100000 : ℝ) (31839/20000 : ℝ) (41553/50000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
