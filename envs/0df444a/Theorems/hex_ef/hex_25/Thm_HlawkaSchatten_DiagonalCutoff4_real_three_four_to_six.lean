-- Prove2me | Theorems.hex_ef.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_four_to_six
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_four_to_six
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T00:45:13.948488+00:00
-- url     : https://prove2.me/theorems/ef250dcd-b74c-4162-aadf-1f68c353d915
-- title:
--   The remaining real three-dimensional Hlawka interval [4,6]
-- statement:
--   For every real $p\in[4,6]$ and $x,y,z\in\mathbb R^3$, let $S=\|x\|_p+\|y\|_p+\|z\|_p$, $T=\|x+y+z\|_p$, and $P=\|x+y\|_p+\|x+z\|_p+\|y+z\|_p$. With the unchanged campaign cyclic constant $K_p$, prove
--   $$S-T\le K_p(2S-P).$$
--   This interval is proved on Prove2Me. Exact sign and coordinate localization, 774 adjoining exponent intervals, and the curvature-and-averaging criterion establish the inequality throughout $[4,6]$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . The real interval [4,6] is proved: https://prove2.me/theorems/ef250dcd-b74c-4162-aadf-1f68c353d915 . The proved cutoff-six theorem covers p >= 6: https://prove2.me/theorems/cc454546-564a-4781-a821-e78176963c44 .

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.real_three_four_to_six :
    ∀ p : ℝ, 4 ≤ p → p ≤ 6 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
