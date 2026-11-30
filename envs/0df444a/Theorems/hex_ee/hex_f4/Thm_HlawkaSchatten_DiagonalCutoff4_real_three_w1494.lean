-- Prove2me | Theorems.hex_ee.hex_f4.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1494
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1494
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:01:17.664064+00:00
-- url     : https://prove2.me/theorems/eef4c514-9ee5-457d-820a-9258cb361772
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4483/1024 ≤ p ≤ 4485/1024
-- statement:
--   For every real p in [4483/1024,4485/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1494 (p : ℝ) (hpa : (4483/1024 : ℝ) ≤ p) (hpb : p ≤ (4485/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
