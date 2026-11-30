-- Prove2me | Theorems.hex_ed.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p008_b031
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b031
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:16:29.720802+00:00
-- url     : https://prove2.me/theorems/edd2464d-f199-4551-84e4-8cd70a45c743
-- title:
--   Hlawka distinct profile 8, finite certificate block 32
-- statement:
--   For p in [17/4,69/16], the canonical charts whose indices lie in [68,69) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b031 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (c : Fin 88) (hlo : 68 ≤ c.val) (hhi : c.val < 69)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
