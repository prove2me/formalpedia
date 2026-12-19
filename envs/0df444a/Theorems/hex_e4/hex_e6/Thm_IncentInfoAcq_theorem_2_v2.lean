-- Prove2me | Theorems.hex_e4.hex_e6.Thm_IncentInfoAcq_theorem_2_v2
-- name    : IncentInfoAcq.theorem_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:19.995927+00:00
-- url     : https://prove2.me/theorems/e4e67da4-e556-5d60-b053-ae56d002e243
-- title:
--   Theorem 2 — under increasing elasticity above 1, $d^*=\min\{d\ge\bar d\mid\lambda(d)d\ge\eta^{-1}(1)\}$ exists and is optimal (corrected: some $\lambda(t)>0$; $\liminf c>1$)
-- statement:
--   If $\varphi$ satisfies increasing elasticity above 1, the cutoff transfer
--   $$d^* = \min\{d \ge \bar d \mid \lambda(d)\,d \ge \eta^{-1}(1)\}, \qquad \bar d = \min\{d \ge 0 \mid \pi(d) \ge 0\},$$
--   is optimal; both minima exist. The cost is lower semicontinuous with a well-posed agent problem, and some admissible transfer induces a positive precision, and $\liminf_{\lambda\to\infty}c(\lambda)>1$ (correction).
--
--   Differences from the source:
--   - correction: the cutoff transfer d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(1)} is optimal (no restriction on the cost) → adds the hypothesis that some admissible transfer induces a positive precision; then d̄ and d* exist and d* is optimal; reason: the proof sets this case aside ('If there is no t such that λ(t) > 0, then the problem is trivial', p. 45, footnote 26); there the set defining d* can be empty: c(0) = 0 and c = 10 on (0, ∞) (lower semicontinuous, well posed) give λ(d) = 0 for every d, so λ(d)d = 0 < η⁻¹(1)
--   - encoding: d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(1)}, d̄ = min{d ≥ 0 | π(d) ≥ 0} ('this minimum is well defined', p. 17; 'd* is well defined', p. 49) → IsDstar ϕ c d*: both minima exist (IsLeast) and the second is d*; π(d) ≥ 0 is Participates; reason: the paper asserts both minima are attained; stating attainment keeps sInf of an empty set out of the statement
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
--   - encoding: transfer t : ℝ → [0, 1] of θ − a with lim_{x→±∞} t(x) = 0 (p. 9) → IsAdmissible t: measurable, [0, 1]-valued, Tendsto t (cocompact ℝ) (𝓝 0); reason: measurability makes expected transfers integrals; the cocompact limit is the limit at ±∞
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
--   - encoding: optimal transfer: solves problem (1) and induces truthful reporting (p. 12) → IsOptimal: admissible, λ(t′) ≤ λ(t) for every admissible t′, and the zero report displacement is optimal at λ(t); reason: problem (1) maximizes λ under IC and IR, with the principal's tie-break λ(t) = max argmax (p. 15); when no transfer induces positive precision every transfer is optimal (footnote 26, p. 45)
--   - correction: no restriction on the cost at infinity → costs with $\liminf_{\lambda\to\infty}c(\lambda)>1$ (in addition to well-posedness); reason: for Gaussian $\varphi$ and the continuous cost $c(\lambda)=\max\{0,\,2\Phi(\sqrt\lambda)-1-(1+\lambda^{1/4})^{-1}\}$, which increases to $1=\sup E$, the agent's problem is well posed for every admissible transfer but the precisions induced by cutoffs $d\to0$ are unbounded, so no optimal transfer exists. The source mentions $\lim_{\lambda\to+\infty}c(\lambda)>1$ only as a sufficient condition for the argmax to exist (footnote 18, p. 12); it is needed for an optimal transfer to exist. Since rewards lie in $[0,1]$, the condition bounds the precisions the agent can be induced to choose
--
--   **Formalization Note.** This statement supersedes `IncentInfoAcq.theorem_2`, which did not bound the cost from below at infinity and was disproved. It has not been proved.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Theorem 2, p. 17; proof pp. 45–49

import Mathlib
import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff

namespace IncentInfoAcq

/-- **Theorem 2** (arXiv:2410.13978v5, p. 17; corrected: some transfer induces positive precision).
If `ϕ` satisfies increasing elasticity above 1, the cutoff transfer
`d* = min{d ≥ d̄ | λ(d) d ≥ η⁻¹(1)}`, with `d̄ = min{d ≥ 0 | π(d) ≥ 0}`, is optimal. Both minima
exist.

**Formalization Note** The hypothesis that some admissible transfer induces a positive precision
excludes the trivial case of the proof (p. 45, footnote 26), where the set defining `d*` can be empty.

Corrected version: costs are in addition bounded away from `1` from above at infinity,
`liminf_{λ→∞} c(λ) > 1` (footnote 18's sufficient condition). Without it the induced precisions of
cutoff transfers can be unbounded and no optimal transfer exists (Gaussian `ϕ`, a continuous cost
increasing to `1` slowly). -/
theorem theorem_2_v2 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosed ϕ c)
    (hlim : (∃ L : ℝ, 1 < L ∧ ∀ᶠ lam in Filter.atTop, L ≤ c lam))
    (hpos : ∃ t, IsAdmissible t ∧ 0 < inducedPrecision ϕ c t) :
    ∃ dstar, IsDstar ϕ c dstar ∧ IsOptimal ϕ c (cutoff dstar) := by sorry

end IncentInfoAcq
