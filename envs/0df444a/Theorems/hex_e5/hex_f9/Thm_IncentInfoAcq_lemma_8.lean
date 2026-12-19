-- Prove2me | Theorems.hex_e5.hex_f9.Thm_IncentInfoAcq_lemma_8
-- name    : IncentInfoAcq.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:57.898628+00:00
-- url     : https://prove2.me/theorems/e5f9848b-1fd8-5b7b-b222-3a59ea0cda87
-- title:
--   Lemma 8 — if cutoffs are optimal for all increasing convex $C^1$ costs and $\eta(\lambda^*d^*)\ge1$, then $\eta(x_1)\le\eta(x_2)$ across $\lambda^*d^*$
-- statement:
--   Suppose that for every increasing, convex and continuously differentiable cost function there exists an optimal transfer that is a cutoff transfer. For such a cost $c$, let $d^*$ be an optimal cutoff and $\lambda^* = \lambda(d^*)$ the induced precision, with $\eta(\lambda^* d^*) \ge 1$. Then $\eta(x_1) \le \eta(x_2)$ for all $x_1 \in [0, \lambda^* d^*)$ and $x_2 \in [\lambda^* d^*, +\infty)$.
--
--   Differences from the source:
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - reading: increasing, convex, and continuously differentiable cost function → MonotoneOn, ConvexOn and ContDiffOn ℝ 1 on [0, ∞) (one-sided derivative at 0); reason: the paper uses 'increasing' for weakly increasing (footnote 7, Appendix A) and costs are defined on [0, ∞)
--   - encoding: optimal transfer: solves problem (1) and induces truthful reporting (p. 12) → IsOptimal: admissible, λ(t′) ≤ λ(t) for every admissible t′, and the zero report displacement is optimal at λ(t); reason: problem (1) maximizes λ under IC and IR, with the principal's tie-break λ(t) = max argmax (p. 15); when no transfer induces positive precision every transfer is optimal (footnote 26, p. 45)
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 8, Appendix C, p. 51

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Lemma 8** (arXiv:2410.13978v5, Appendix C, p. 51). Suppose that for every increasing, convex
and continuously differentiable cost function there exists an optimal transfer that is a cutoff
transfer. For such a cost `c`, let `d*` be an optimal cutoff and `λ* = λ(d*)` the induced precision,
with `η(λ*d*) ≥ 1`. Then `η(x₁) ≤ η(x₂)` for all `x₁ ∈ [0, λ*d*)` and `x₂ ∈ [λ*d*, ∞)`.

**Formalization Note** As in Theorem 1, the costs range over those for which the agent's problem is
well posed (`WellPosed`), and `η(0) = 0`. -/
theorem lemma_8 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ)
    (H2 : ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
      ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosed ϕ c → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d))
    (c : ℝ → ℝ) (hmono : MonotoneOn c (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) c)
    (hC1 : ContDiffOn ℝ 1 c (Set.Ici 0)) (hwp : WellPosed ϕ c) (dstar : ℝ) (hd : 0 ≤ dstar)
    (hopt : IsOptimal ϕ c (cutoff dstar))
    (heta : 1 ≤ eta ϕ (inducedPrecision ϕ c (cutoff dstar) * dstar)) :
    ∀ x1 x2 : ℝ, 0 ≤ x1 → x1 < inducedPrecision ϕ c (cutoff dstar) * dstar →
      inducedPrecision ϕ c (cutoff dstar) * dstar ≤ x2 → eta ϕ x1 ≤ eta ϕ x2 := by sorry

end IncentInfoAcq
