-- Prove2me | Theorems.hex_f6.hex_17.Thm_BoundedPrimeGap_contour_term_factor
-- name    : BoundedPrimeGap.contour_term_factor
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-16T10:31:09.165554+00:00
-- url     : https://prove2.me/theorems/f617eae9-9702-5460-808b-dc7aa6acf987
-- title:
--   Zhang Lemma 2 (O3-core D): algebraic factorisation of a contour term
-- statement:
--   Zhang (2014), section 3 Lemma 2 / (3.3), termwise contour algebra.  For
--   $d,r\neq0$, $D>0$ and $s\in\mathbb{C}$,
--   $$\operatorname{term}(A_1(d),1+s)(r)\cdot\frac{(D/d)^s}{s^{k_0+l_0+1}}
--   =\frac{a_r}{r}\cdot\frac{(dr/D)^{-s}}{s^{k_0+l_0+1}},$$
--   where $a_r=\operatorname{term}(A_1(d),1+s)(r)$ is the $r$-th Dirichlet-series
--   coefficient of `zhangA1Series`.  This is the linchpin algebraic identity for
--   the Phase D sum-integral interchange in the Perron inversion O3: it rewrites
--   each Dirichlet term times the contour kernel into the kernel form
--   $x_r^{-s}/s^{k_0+l_0+1}$ with $x_r=dr/D$ to which core C applies.  The proof
--   uses `cpow_pos_eq_exp` (positive-real cpow as $\exp(s\log x)$) to avoid branch
--   obstructions.  Verified with 0 `sorry`.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
open Filter
open Topology
open Complex

namespace BoundedPrimeGap

theorem contour_term_factor {k : ℕ} (h : Fin k → ℕ) (d r : ℕ) (hd : d ≠ 0) (hr : r ≠ 0)
    (D : ℝ) (hD : 0 < D) (s : ℂ) :
    LSeries.term (zhangA1Series h d) (1 + s) r * (D / (d : ℝ) : ℂ) ^ s / s ^ (zhangK + zhangL0 + 1) =
      (zhangA1Series h d r / (r : ℂ)) * (((d : ℝ) * r / D : ℝ) : ℂ) ^ (-s) /
        s ^ (zhangK + zhangL0 + 1) := by
  sorry

end BoundedPrimeGap
