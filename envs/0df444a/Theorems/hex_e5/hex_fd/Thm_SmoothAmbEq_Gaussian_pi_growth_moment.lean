-- Prove2me | Theorems.hex_e5.hex_fd.Thm_SmoothAmbEq_Gaussian_pi_growth_moment
-- name    : SmoothAmbEq.Gaussian.pi_growth_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:59:55.838841+00:00
-- url     : https://prove2.me/theorems/e5fd1f12-96b7-5639-9821-08709a99870a
-- title:
--   Moment bound |π|^p ≤ C₃(e^{β²} + |x|^{p/2}) under the growth condition of Proposition 5.2
-- statement:
--   Let $\pi:[0,T)\times\mathbb R^2\to\mathbb R$ be a feedback strategy that satisfies the growth condition of Proposition 5.2: for some $C>0$,
--   $$|\pi(t,x,\beta)|\le C\Big(1+|\beta|+\sqrt{\log(1+|x|)}\Big),\qquad (t,x,\beta)\in[0,T)\times\mathbb R^2 .$$
--
--   **Claim.** For every exponent $p\ge0$ there is a constant $C_3>0$ such that
--   $$|\pi(t,x,\beta)|^p\le C_3\Big(e^{\beta^2}+|x|^{p/2}\Big),\qquad (t,x,\beta)\in[0,T)\times\mathbb R^2 .$$
--
--   This is the bound on $|\pi|^p$ in the proof of Lemma D.1, obtained there via the intermediate chain $|\pi|^p\le(Ce^{|\beta|}+C|x|^{1/2})^p\le C_2(e^{p|\beta|}+|x|^{p/2})$. It turns the moment estimate for the wealth $X^{z,\pi}$ into one involving only $\mathbf E[e^{(\beta^z_u)^2}]$, which Lemma C.1 controls, and a lower moment $\mathbf E|X^{z,\pi}_u|^{p/2}$, which closes the Gronwall-type argument. The paper uses it for $p\ge2$; the statement holds for every $p\ge0$.
--
--   **Formalization Note** Powers $|x|^{p/2}$ and $|\pi|^p$ are real powers (`Real.rpow`) of nonnegative numbers.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix D (Proof of Proposition 5.2), proof of Lemma D.1, the inequality |π(t,x,β)|^p ≤ (Ce^{|β|}+C|x|^{1/2})^p ≤ C_{2,p}(e^{p|β|}+|x|^{p/2}) ≤ C_{3,p}(e^{β²}+|x|^{p/2}) derived from the growth condition of Proposition 5.2

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix D, proof of Lemma D.1, the moment bound on the strategy: if `π` satisfies the growth
condition of Proposition 5.2, `|π(t,x,β)| ≤ C(1 + |β| + √log(1 + |x|))` on `[0, T) × ℝ²`, then for
every `p ≥ 0` there is `C₃ > 0` with `|π(t,x,β)|^p ≤ C₃(e^{β²} + |x|^{p/2})`. -/
theorem pi_growth_moment (M : Model) (π : Strategy) (C : ℝ) (hC : 0 < C)
    (hπ : ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ,
      |π t x β| ≤ C * (1 + |β| + Real.sqrt (Real.log (1 + |x|))))
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C₃ > (0 : ℝ), ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ,
      |π t x β| ^ p ≤ C₃ * (Real.exp (β ^ 2) + |x| ^ (p / 2)) := by
  sorry

end SmoothAmbEq.Gaussian
