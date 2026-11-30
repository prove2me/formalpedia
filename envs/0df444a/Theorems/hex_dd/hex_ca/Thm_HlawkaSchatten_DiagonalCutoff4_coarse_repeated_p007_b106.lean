-- Prove2me | Theorems.hex_dd.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p007_b106
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p007_b106
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:27:17.654086+00:00
-- url     : https://prove2.me/theorems/ddca74b8-6ce4-45dd-8f78-8f6b66de2fc9
-- title:
--   Hlawka repeated profile 7, finite certificate block 107
-- statement:
--   For p in [39/8,5], the canonical charts whose indices lie in [318,321) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p007_b106 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (c : Fin 323) (hlo : 318 ≤ c.val) (hhi : c.val < 321)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
