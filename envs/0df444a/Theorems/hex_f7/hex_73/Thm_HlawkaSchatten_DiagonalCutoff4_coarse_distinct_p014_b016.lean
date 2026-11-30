-- Prove2me | Theorems.hex_f7.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b016
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p014_b016
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:56:23.376599+00:00
-- url     : https://prove2.me/theorems/f7732576-71fd-4bc7-85c1-002df28cec4b
-- title:
--   Hlawka distinct profile 14, finite certificate block 17
-- statement:
--   For p in [37/8,75/16], the canonical charts whose indices lie in [32,34) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p014_b016 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ))
    (c : Fin 88) (hlo : 32 ≤ c.val) (hhi : c.val < 34)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
