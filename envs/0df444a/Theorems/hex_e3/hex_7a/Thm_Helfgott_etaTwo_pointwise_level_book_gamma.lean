-- Prove2me | Theorems.hex_e3.hex_7a.Thm_Helfgott_etaTwo_pointwise_level_book_gamma
-- name    : Helfgott.etaTwo_pointwise_level_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:24:07.159846+00:00
-- url     : https://prove2.me/theorems/e37a9e03-b8cc-5e10-92b9-f59fbfd61aa9
-- title:
--   [gamma] Prop 11.2.3-prime level bound for the eta-two sum (book constants)
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.etaTwo_pointwise_level_book. Level bound at an arbitrary scale (Prop 11.2.3' of the book, with the book's closed forms). For $y>0$, $w>0$, a natural number $n$ with $670\le \min(1,w)\,n$ and $2.16\cdot10^{20}\le wy$, and for $\alpha$ outside the major arcs $\mathfrak M_{8,n}(y)$: if a real $G$ dominates the level function
--   $$g_{wy}(\min(1,w)n)=\frac{(R(wy,2\min(1,w)n)\log(2\min(1,w)n)+0.8764)\sqrt{F_r(\min(1,w)n)}+2.511}{\sqrt{2\min(1,w)n}}+\frac{L_g(2\min(1,w)n)}{\min(1,w)n}+3.8(wy)^{-1/6}$$
--   whenever $\min(1,w)n\le (wy)^{1/3}/6$, and also satisfies $\frac{0.276(wy)^{5/6}(\log wy)^{3/2}+1234(wy)^{2/3}\log wy}{wy}\le G$, then
--   $$\|S_{\eta_2}(\alpha,wy)\|\ \le\ G\,(wy).$$
--   The two alternatives are the two branches of Theorem 3.1.1 (the large-sieve count with $g_y$ when $n$ is short, the second-case function $h$ when it is not); the constant $2.16\cdot10^{20}$ is where the truncation of $\mathfrak M_{8,n}$ becomes effective.
-- source:
--   True-gamma mirror of Helfgott.etaTwo_pointwise_level_book; calr3/ternary-goldbach, MinorArcs/Prop1123b.lean (norm_S_eta2_le_of_not_mem)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_pointwise_level_book_gamma (y w G : ℝ) (n : ℕ) (α : AddCircle (1 : ℝ))
    (hy : 0 < y) (hα : α ∉ majorArcs 8 n y) (hw : 0 < w)
    (hz : 2.16e20 ≤ w * y) (hlow : 670 ≤ min 1 w * (n : ℝ))
    (hG1 : min 1 w * (n : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) / 6 →
      gxbook (w * y) (min 1 w * (n : ℝ)) ≤ G)
    (hG2 : 0.276 * (w * y) ^ (5 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) +
      1234 * (w * y) ^ (2 / 3 : ℝ) * Real.log (w * y) ≤ G * (w * y)) :
    ‖coordinatedExpSum etaTwo (w * y) α‖ ≤ G * (w * y) := by sorry

end Helfgott
