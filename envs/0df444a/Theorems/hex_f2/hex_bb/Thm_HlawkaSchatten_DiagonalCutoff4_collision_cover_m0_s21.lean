-- Prove2me | Theorems.hex_f2.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_cover_m0_s21
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_cover_m0_s21
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T11:26:20.646046+00:00
-- url     : https://prove2.me/theorems/f2bba83e-3fef-4216-8fe9-2becef015e4e
-- title:
--   Hlawka repeated-coordinate symmetry cover 0, sign pattern 21
-- statement:
--   On the exponent interval $[4,33/8]$, no normalized ordered chart has the displayed signs and dominant-coordinate pattern [0, 0, 0]. All eight orders of the two remaining coordinates are covered. The exact parameters and sign matrix are specified in the formal statement.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_cover_m0_s21 (p : ℝ) (hpa : (4:ℝ) ≤ p) (hpb : p ≤ (33/8:ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X orders ![![true, true, true], ![false, true, false], ![true, false, true]])
    (hm0 : orders 0 0=0) (hm1 : orders 1 0=0) (hm2 : orders 2 0=0) : False := by sorry
