-- Prove2me | Theorems.hex_fe.hex_ab.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p003_b017
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b017
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:52:03.250796+00:00
-- url     : https://prove2.me/theorems/feab3f5b-f04f-4d38-ab4d-87f2a6c2b683
-- title:
--   Hlawka repeated profile 3, finite certificate block 18
-- statement:
--   For p in [35/8,9/2], the canonical charts whose indices lie in [51,54) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b017 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 323) (hlo : 51 ≤ c.val) (hhi : c.val < 54)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
