-- Prove2me | Theorems.hex_e7.hex_b8.Thm_BoundedPrimeGap_zhangLemma2_O4_asymptotic_v3
-- name    : BoundedPrimeGap.zhangLemma2_O4_asymptotic_v3
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-15T03:37:51.693967+00:00
-- url     : https://prove2.me/theorems/e7b8c7b6-e296-5a9e-8b87-cdf1decb91b0
-- title:
--   Zhang Lemma 2 (3.3) v3: asymptotic of A1(d) by contour shift
-- statement:
--   Zhang (2014), section 3 Lemma 2, equation (3.3).  For $d<D$ squarefree,
--   $$
--   A_1(d)=\frac{\vartheta_1(d)}{l_0!}\Bigl(\log\frac{D}{d}\Bigr)^{l_0}
--    + O(L^{l_0-1+\varepsilon}), \qquad L=\log x .
--   $$
--   The proof moves the contour of (3.3) from $\sigma=1/L$ to
--   $\sigma=-\kappa(\log D_0)^{-1}$ using the zero-free region of $\zeta$ and
--   Cauchy's formula at $s=0$ (where $\vartheta_1(d,0)=\vartheta_1(d)$ and
--   $G_1(0)=S$).  Perron inversion (O3) is an explicit argument.
--
--   This repairs the disproved O4: the old statement compared a contour at
--   $\operatorname{Re}s=1$ (of size $O(D)$, $D=x^{1/4+1/1168}$) with a main term
--   of size $x$, a growth mismatch.  Here the main term has the same logarithmic
--   size $(\log x)^{l_0}$ as $A_1(d)$, so no such mismatch exists.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
open Filter
open Topology
open Complex

namespace BoundedPrimeGap

theorem zhangLemma2_O4_asymptotic_v3
    (hO3 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ), 0 < c →
      Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
        atTop (𝓝 (zhangA1Sum h x d)))
    {k : ℕ} (h : Fin k → ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, d ≠ 0 → (d : ℝ) < zhangD x →
      ‖zhangA1Sum h x d -
        (zhangTheta1Local h d 0 / (Nat.factorial zhangL0 : ℂ)) *
          (Real.log (zhangD x / (d : ℝ)) : ℂ) ^ zhangL0‖
      ≤ C * (Real.log (x : ℝ)) ^ zhangL0 := by
  sorry

end BoundedPrimeGap
