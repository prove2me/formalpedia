-- Prove2me | Theorems.hex_fa.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1309
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1309
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:27:29.463795+00:00
-- url     : https://prove2.me/theorems/fac54027-1bca-430b-a7c6-64f12d662ff7
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 1067/256 ≤ p ≤ 4269/1024
-- statement:
--   For every real p in [1067/256,4269/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1309 (p : ℝ) (hpa : (1067/256 : ℝ) ≤ p) (hpb : p ≤ (4269/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
