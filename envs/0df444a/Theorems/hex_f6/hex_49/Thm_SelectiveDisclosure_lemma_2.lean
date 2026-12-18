-- Prove2me | Theorems.hex_f6.hex_49.Thm_SelectiveDisclosure_lemma_2
-- name    : SelectiveDisclosure.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:11.246487+00:00
-- url     : https://prove2.me/theorems/f6493f7b-0650-57a0-b2b9-30f7c558ea3e
-- title:
--   Lemma 2 — in every PEBE the receiver is sure t ≥ k−1 at h ∈ H_k, puts no weight outside supp(π̂_h), and holds the naive belief at H_{n+1} when n = max supp(p)
-- statement:
--   Under Assumptions 1-2, let $(\sigma_s,\alpha,\nu)$ be a PEBE and $\mu$ its conditional beliefs. For every receiver information set $h\in H_k$: (1) $\mu(\{t\ge k-1\}\mid h)=1$; (2) $\mu(\{\theta\in\mathrm{supp}(\hat\pi_h)\}\mid h)=1$; (3) if $n=\max\mathrm{supp}(p)$ and $h\in H_{n+1}$, then $\mu(\theta\mid h)=\hat\pi_h(\theta)$ for every $\theta$.
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: an all-set, countably additive conditional probability kernel on feasible plays with the chain rule; the receiver's final move is not part of the play; reason: this is the paper's full-power-set CPS without an atomicity restriction; the receiver moves last and every result uses only beliefs at the receiver's and sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: every receiver information set h ∈ H → every h with a feasible play (Play.recvInfo p h nonempty); reason: a list of pairs that no feasible play produces is not an information set
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: "n = max supp(p)" → p n ≠ 0 and every t with p t ≠ 0 satisfies t ≤ n; reason: the same condition; it includes that supp(p) is finite
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 2, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

open Play

/-- **Lemma 2** (arXiv:2601.05914v1, Lemma 2, p. 21, PDF 22). In every PEBE `(σs, α, ν)`, at every
receiver information set `h ∈ H_k`:
1. the receiver is sure that `t ≥ k − 1`;
2. the receiver is sure that `θ ∈ supp(π̂_h)`;
3. if `n = max supp(p)` and `h ∈ H_{n+1}`, the receiver's belief about `θ` is the naive belief
   `π̂_h`. -/
theorem lemma_2 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (ν : ConditionalLaw (Play Θ)) (hpebe : IsPEBE E p σs α ν)
    (h : Hist Θ) (hh : (recvInfo p h).Nonempty) :
    ν (recvInfo p h) {P | h.length - 1 ≤ P.t} = 1 ∧
    ν (recvInfo p h) {P | 0 < naiveBelief E h P.θ} = 1 ∧
    (∀ n : ℕ, p n ≠ 0 → (∀ t, p t ≠ 0 → t ≤ n) → h.length = n + 1 →
      ∀ θ, recvBelief ν p h θ = naiveBelief E h θ) := by sorry

end SelectiveDisclosure
