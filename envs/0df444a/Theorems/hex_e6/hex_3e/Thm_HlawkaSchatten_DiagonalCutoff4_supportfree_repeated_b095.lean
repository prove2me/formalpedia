-- Prove2me | Theorems.hex_e6.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b095
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b095
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:49:42.402188+00:00
-- url     : https://prove2.me/theorems/e63e51b3-e7b3-400e-9a11-aeb6ae4e3e73
-- title:
--   Reusable support-free repeated-chart block 285 to 287
-- statement:
--   For 21/4 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [285,288).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b095 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 285 ≤ c.val) (hhi : c.val < 288)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
