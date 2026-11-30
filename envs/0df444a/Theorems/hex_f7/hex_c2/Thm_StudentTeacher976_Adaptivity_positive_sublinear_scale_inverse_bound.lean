-- Prove2me | Theorems.hex_f7.hex_c2.Thm_StudentTeacher976_Adaptivity_positive_sublinear_scale_inverse_bound
-- name    : StudentTeacher976.Adaptivity.positive_sublinear_scale_inverse_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:05:54.353568+00:00
-- url     : https://prove2.me/theorems/f7c21c60-1a84-5e69-b12b-d5c4ca551063
-- title:
--   Inverting the sublinear raw-size inequality
-- statement:
--   Let $\varepsilon>0$ and let $m,n$ be real numbers with $m>0$. If
--
--   $$m\le n\,m^{1-\varepsilon},$$
--
--   then
--
--   $$m\le n^{1/\varepsilon}.$$
--
--   This quantitative inversion of sublinear growth applies to the exact size equations in Appendix A: if $m=nk$, $k=g(m)$ and $g(m)\le m^{1-\varepsilon}$, it bounds the raw size in terms of the decision-input size. No upper restriction on $\varepsilon$ is imposed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Appendix A pp39–40: m=n*p(n), p(n)=g(m), and 1<=g(m)<=m^(1-epsilon). Derived real-variable inversion of the resulting inequality m<=n*m^(1-epsilon).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.positive_sublinear_scale_inverse_bound (ε : ℝ) (hε : 0 < ε) (m n : ℝ) (hm : 0 < m)
    (hscale : m ≤ n * m ^ (1 - ε)) : m ≤ n ^ (1 / ε) := by sorry
