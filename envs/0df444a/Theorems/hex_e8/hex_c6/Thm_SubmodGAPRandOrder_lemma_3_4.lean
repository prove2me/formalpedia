-- Prove2me | Theorems.hex_e8.hex_c6.Thm_SubmodGAPRandOrder_lemma_3_4
-- name    : SubmodGAPRandOrder.lemma_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:09.708767+00:00
-- url     : https://prove2.me/theorems/e8c6c521-09fa-5927-9abe-dd311b274561
-- title:
--   Lemma 3.4 — E[f(y(ℓ) | y(ℓ+))] ≥ (β/n) f(x*) − (1/ℓ) E[f(y(ℓ+))] for the tentative assignments
-- statement:
--   Run Algorithm 1 with sampling length $t$ and a fractional $\beta$-approximate subroutine. For every $\ell\in\{t+1,\dots,n\}$ the tentative assignments satisfy
--   $$\mathbb E\big[f(y^{(\ell)}\mid y^{(\ell+)})\big]\ge\frac\beta n f(x^*)-\frac1\ell\,\mathbb E\big[f(y^{(\ell+)})\big],$$
--   the expectations being over the arrival order, the agent draws and the subroutine's randomness.
--
--   Differences from the source:
--   - encoding: assignments x ∈ {0,1}^{n×m}, items [n], agents [m] → sets of pairs Finset (Fin n × Fin m); items Fin n, agents Fin m; round ℓ is the 0-based index ℓ − 1 of π; reason: Lean convention; same instances
--   - reading: costs c_{i,j} (sign not stated) → 0 ≤ c_{i,j} in every instance (with B_j > 0 and c_{i,j} ≤ B_j); reason: the paper calls them costs and applies Markov's inequality to sums of them (proof of Lemma 3.3, p. 9); excluded case: negative costs
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - generalization: sampling length ⌊n/√e⌋ of Algorithm 1 → any sampling length t ∈ ℕ; reason: the analysis treats the last sampling round t as a parameter (p. 7); t = ⌊n/√e⌋ is an instance
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.4, p. 10

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms

namespace SubmodGAPRandOrder

/-- **Lemma 3.4** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma 3.4, p. 10). Run Algorithm 1 with sampling length `t` and a
fractional `β`-approximate subroutine. For every `ℓ ∈ {t+1, …, n}` the tentative assignments satisfy
`E[f(y(ℓ) | y(ℓ+))] ≥ (β/n) f(x*) − (1/ℓ) E[f(y(ℓ+))]`.

**Formalization Note.** `y(ℓ) = yAt t π j ℓ` is the tentative assignment of round `ℓ` (realized or
not) and `y(ℓ+) = yAfter t π j ℓ` the union of the tentative assignments of rounds `ℓ+1, …, n`;
`f(A | B) = setMarginal f A B = f(A ∪ B) − f(B)`. Expectations are over the law
`gapRunDist I sub t` of a run. `f(x*) = I.opt`. The sampling length `t` is arbitrary (the paper's
analysis parameter, p. 7). The subroutine
`sub` is a fractional `β`-approximate assignment subroutine (`IsApproxSubroutine`: local, feasible
for (2) on the revealed set, `E[F(x̃(Q))] ≥ β f(x*(Q))`), `0 ≤ β ≤ 1`. -/
theorem lemma_3_4 {n m : ℕ} (I : Instance n m) (sub : Subroutine n m) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsub : IsApproxSubroutine sub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) :
    β / n * I.opt - 1 / ℓ * expect (gapRunDist I sub t) (fun r => I.f (yAfter t r.1 r.2.2 ℓ)) ≤
      expect (gapRunDist I sub t)
        (fun r => setMarginal I.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ)) := by sorry

end SubmodGAPRandOrder
