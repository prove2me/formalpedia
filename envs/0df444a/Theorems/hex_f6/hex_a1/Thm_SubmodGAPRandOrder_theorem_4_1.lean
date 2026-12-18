-- Prove2me | Theorems.hex_f6.hex_a1.Thm_SubmodGAPRandOrder_theorem_4_1
-- name    : SubmodGAPRandOrder.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:21.45674+00:00
-- url     : https://prove2.me/theorems/f6a1f84d-f258-5bbb-9439-ebbfcd30f279
-- title:
--   Theorem 4.1 — SubMatching with a β-approximate subroutine is β(√2 − 1)e^{√2−2}-competitive
-- statement:
--   For the submodular secretary matching problem in the random-order model, SubMatching (Algorithm 3, sampling length $\lfloor n/e^{2-\sqrt2}\rfloor$) run with any fractional $\beta$-approximate matching subroutine is an $\alpha$-competitive randomized algorithm with
--   $$\alpha=\beta\big(\sqrt2-1\big)e^{\sqrt2-2}:$$
--   its output is always a matching, and $\mathbb E[f(M)]\ge(\alpha-o(1))f(M^*)$ for every instance with $n$ online vertices, where $M^*$ is an optimal matching and the $o(1)$ depends only on $n$.
--
--   Differences from the source:
--   - encoding: f : 2^E → ℝ normalized monotone submodular on the edge set → f on all sets of pairs U × V, normalized monotone submodular; matchings and fractional matchings use only edges of E; reason: every such f on 2^E extends by S ↦ f(S ∩ E); only values on edge sets are used
--   - reading: β, "the approximation" (range not stated) → 0 ≤ β ≤ 1; reason: β is the approximation ratio of a maximization subroutine; α = β(…) must lie in [0, 1] (p. 7)
--   - reading: "there exists an α-competitive randomized algorithm … where β is the approximation"  → the specific algorithm of the proof run with an arbitrary β-approximate subroutine is α-competitive; reason: the proof claims the result for that algorithm (p. 13, p. 16); an existence form over all algorithms would follow from β = 1 alone
--   - generalization: F(x̃(Q_ℓ)) ≥ β f(x*(Q_ℓ)) for the computed x̃ (p. 7) → E_x̃[F(x̃(Q))] ≥ β f(x*(Q)) over the subroutine's randomness, for every Q; reason: the proofs use only the expectation (pp. 9–11); the pointwise guarantee implies it, so the paper's subroutines are covered
--   - encoding: "potentially randomized computation" of x̃(Q_ℓ) using only the revealed items Q_ℓ → the law of x̃(Q) is a probability mass function depending only on the set Q and on the instance restricted to Q (IsLocal); reason: a randomized computation draws countably many outcomes; locality is the online-information clause of p. 7
--   - encoding: o(1), a term vanishing as n → ∞ → a function ε : ℕ → ℝ with ε(n) → 0, chosen before the number of agents, the instance, the subroutine and β; reason: the paper's o(1) depends on n only (p. 7)
--   - encoding: the computed matching is feasible (for every run) → for every run of positive probability; reason: a run of probability 0 is never executed; with a feasible subroutine only edges of E are ever drawn
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Theorem 4.1, p. 14 (proof pp. 16–17)

import Mathlib
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Theorem 4.1** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Theorem 4.1, p. 14; proof pp. 16–17). SubMatching (Algorithm 3,
sampling length `⌊n/e^{2−√2}⌋`) run with a fractional `β`-approximate matching subroutine is an
`α`-competitive randomized algorithm for the submodular secretary matching problem in the
random-order model, with `α = β(√2 − 1)e^{√2−2}`: its output is always a matching and
`E[f(M)] ≥ (α − o(1)) f(M*)`.

**Formalization Note.** The algorithm is online by construction (local subroutine; round `ℓ` uses
the revealed vertices, their edges, `f` on their pairs, and its own draws). "Always a matching" is
stated for every run in the support of the run law (a zero-probability draw of a non-edge is never
made). The `o(1)` is a function `ε(n) → 0` of `n = |U|` only, chosen before `p`, the graph, `f`,
the subroutine and `β`. The subroutine `msub` is a fractional `β`-approximate matching
subroutine (`IsMatchApproxSubroutine`: local, a fractional matching on `Q ∪ V`,
`E[F(x̃(Q))] ≥ β f(M*(Q))`), `0 ≤ β ≤ 1`. -/
theorem theorem_4_1 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n p : ℕ) (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ),
        0 ≤ β → β ≤ 1 → IsMatchApproxSubroutine msub β →
        (∀ r ∈ (matchRunDist G msub (matchThreshold n)).support,
          G.IsMatching (alg3Out (matchThreshold n) r)) ∧
        (β * ((Real.sqrt 2 - 1) * Real.exp (Real.sqrt 2 - 2)) - ε n) * G.optMatch ≤
          expect (matchRunDist G msub (matchThreshold n))
            (fun r => G.f (alg3Out (matchThreshold n) r)) := by sorry

end SubmodGAPRandOrder
