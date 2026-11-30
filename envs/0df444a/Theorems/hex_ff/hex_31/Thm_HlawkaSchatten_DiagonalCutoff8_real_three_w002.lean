-- Prove2me | Theorems.hex_ff.hex_31.Thm_HlawkaSchatten_DiagonalCutoff8_real_three_w002
-- name    : HlawkaSchatten.DiagonalCutoff8.real_three_w002
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T15:28:22.296973+00:00
-- url     : https://prove2.me/theorems/ff3173d1-6abd-4e66-adc9-3b9169e48e66
-- title:
--   Sharp real-three-dimensional Hlawka bound for 65/8 <= p <= 131/16
-- statement:
--   For $p\in[65/8,131/16]$ and $x,y,z\in\mathbb R^3$, let $S$ be the sum of their $\ell_p$ norms, $T$ the norm of their total, and $G=2S-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p$. Then
--   $$S-T\le K_pG,$$
--   where $K_p$ is the campaign cyclic constant. This is one of 32 adjoining intervals covering $[8,12]$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Generic norm, Bernoulli, permutation and Hessian arguments retain the Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff8.real_three_w002 (p : ℝ) (hpa : (65/8 : ℝ) ≤ p) (hpb : p ≤ (131/16 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
