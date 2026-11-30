-- Prove2me | Theorems.hex_f0.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_window01
-- name    : HlawkaSchatten.DiagonalCutoff16.real_three_window01
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-25T22:09:40.948449+00:00
-- url     : https://prove2.me/theorems/f0d43b9a-36cc-49fd-8e50-7d2b2dcd418e
-- title:
--   Sharp real three-dimensional Hlawka bound for 513/32 <= p <= 257/16
-- statement:
--   For every real exponent $513/32\le p\le 257/16$ and every three vectors $x,y,z\in\mathbb R^3$, let $\|\cdot\|_p$ be the usual coordinate $\ell^p$ norm and set
--   $$S=\|x\|_p+\|y\|_p+\|z\|_p,\quad T=\|x+y+z\|_p,$$
--   $$P=\|x+y\|_p+\|x+z\|_p+\|y+z\|_p.$$
--   Let $K_p$ be the cyclic comparison constant
--   $$K_p=\sup_{1/2\le t\le2}\frac{3(t^p+2)^{1/p}-3^{1/p}|2-t|}{6(t^p+2)^{1/p}-3(2|1-t|^p+2^p)^{1/p}}.$$
--   Then
--   $$S-T\le K_p(2S-P).$$
--   This is one complete exponent window in the cutoff-16 extension. It covers arbitrary real triples in dimension three, including zero vectors and unequal singleton norms. Generic dimension reduction and complex transfer can be applied separately. This theorem alone makes no assertion about exponents outside its stated interval.
-- source:
--   Original cutoff-16 extension, 25 October 2026, complete window 01. Extends Sections 3-5 of Yuxuan Xu, A computer-assisted sharp diagonal Hlawka inequality for real exponents p >= 21, https://github.com/Anchen-AI4Math/hlawka-diagonal-certificates/blob/2f1ec21c8ce4e3d9de33f57119f73f8504de0bd3/paper/main.tex . The normalization, contraction, Hessian and averaging arguments reuse attributed Apache-2.0 Prove2Me proofs; the total-norm barrier and the numerical constants for the present exponent range are new. All reused proofs and new finite comparisons are included in the Lean submission.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff16.real_three_window01 :
    ∀ p : ℝ, (513/32 : ℝ) ≤ p → p ≤ (257/16 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
