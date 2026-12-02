-- Prove2me | Theorems.hex_f4.hex_29.Thm_HKOT23_GKKT_hasSum_integral_exp
-- name    : HKOT23.GKKT.hasSum_integral_exp
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:02.542092+00:00
-- url     : https://prove2.me/theorems/f429c64f-256a-59a1-a7af-36d31dc9fc9e
-- title:
--   Integrating the real exponential power series term by term
-- statement:
--   Let $\mu$ be a measure, let $Y$ be a measurable real-valued function, and let $t\in\mathbb R$. Assume $\omega\mapsto e^{|tY(\omega)|}$ is integrable. Then the series of integrated Taylor terms converges with sum
--   $$\sum_{n=0}^{\infty}\int\frac{(tY)^n}{n!}\,d\mu=\int e^{tY}\,d\mu.$$
--   The formal conclusion is a $\operatorname{HasSum}$ assertion for this series.
--
--   This justifies the exchange of integral and exponential series in the scalar moment-generating-function proof.
-- source:
--   Local proved source: [Solutions/HKOT23ScalarMGF.lean, lines 8–25](/home/krivi/internship/lean/Solutions/HKOT23ScalarMGF.lean:8) (source module Solutions.HKOT23ScalarMGF). Local dominated exponential-series integration lemma for the GKKT20 scalar Bernstein argument; Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.hasSum_integral_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ)
    (he : Integrable (fun ω => Real.exp |t*Y ω|) μ) :
    HasSum (fun n : ℕ => ∫ ω, (t*Y ω)^n/(n.factorial:ℝ) ∂μ)
      (∫ ω, Real.exp (t*Y ω) ∂μ) := by sorry
