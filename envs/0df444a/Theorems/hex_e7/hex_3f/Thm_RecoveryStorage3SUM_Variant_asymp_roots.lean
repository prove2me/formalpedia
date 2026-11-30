-- Prove2me | Theorems.hex_e7.hex_3f.Thm_RecoveryStorage3SUM_Variant_asymp_roots
-- name    : RecoveryStorage3SUM.Variant.asymp_roots
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:44.219916+00:00
-- url     : https://prove2.me/theorems/e73f7a48-88d6-4d6f-91f2-b67553fe1fd9
-- title:
--   Bounds on the integer roots of the parameters
-- statement:
--   For $n\ge1$, $c>0$, $2a\le c$, let $r_1=\lfloor n^{(c-2a)/2c}\rfloor$, $r_2=\lfloor n^{(c+2a)/2c}\rfloor$ and $r_3=\lfloor n^{(3c+2a)/2c}\rfloor$. Then
--
--   $$1\le r_1\le n,\quad n\le4r_1r_2,\quad nr_2\le2r_3,\quad n\le 2r_3,\quad n^2\le4r_1r_3,\quad r_3\le n^2.$$
--
--   These inequalities replace the exact identities $n^{1/2-\varepsilon}\cdot n^{1/2+\varepsilon}=n$ and $n^{1/2-\varepsilon}\cdot n^{3/2+\varepsilon}=n^2$ used in §5.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1, p.13

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

/-- **[pure, real analysis]** Bounds on the three integer roots used by the parameters, for
`n ≥ 1`: with `r₁ = ⌊n^{(c-2a)/2c}⌋`, `r₂ = ⌊n^{(c+2a)/2c}⌋`, `r₃ = ⌊n^{(3c+2a)/2c}⌋`, we have
`1 ≤ r₁ ≤ n`, `n ≤ 4r₁r₂`, `n r₂ ≤ 2r₃`, `n ≤ 2r₃`, `n² ≤ 4r₁r₃`, `r₃ ≤ n²`. -/
theorem asymp_roots (a c n : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ rootP n (c - 2 * a) (2 * c) ∧ (rootP n (c - 2 * a) (2 * c) : ℝ) ≤ n ∧
    (n : ℝ) ≤ 4 * (rootP n (c - 2 * a) (2 * c) : ℝ) * (rootP n (c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) * (rootP n (c + 2 * a) (2 * c) : ℝ) ≤ 2 * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) ≤ 2 * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) ^ 2 ≤ 4 * (rootP n (c - 2 * a) (2 * c) : ℝ) * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ≤ (n : ℝ) ^ 2 := by sorry

end RecoveryStorage3SUM.Variant
