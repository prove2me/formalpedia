-- Prove2me | Theorems.hex_fb.hex_59.Thm_SuperactivatedCheating_StateConversion_perfect_strategy_of_factorization
-- name    : SuperactivatedCheating.StateConversion.perfect_strategy_of_factorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:57:43.320053+00:00
-- url     : https://prove2.me/theorems/fb59f99a-8a2e-54ef-9988-64a9a270b57f
-- title:
--   Exact local conversion $\psi_p \to \phi_q$ from a factorization $p = q\otimes r$
-- statement:
--   This is the 'if' direction of the exact local conversion criterion used in the proof of Theorem 11, stated for arbitrary finite index sets.
--
--   Let $I$ and $J$ be finite sets and let $R$ be a one-point referee register. Let $p\in\mathbb R^I$ have nonnegative entries, let $q\in\mathbb R^J$ be a probability vector, and let $r\in\mathbb R^d$ be a probability vector such that $p = q\otimes r$ up to a permutation, i.e. the multiset of nonzero entries $\{p_i\}$ coincides with the multiset of nonzero entries $\{q_j r_m\}_{(j,m)\in J\times[d]}$. Write
--
--   $$|\psi_p\rangle=\sum_{i\in I}\sqrt{p_i}\,|i,i\rangle,\qquad |\phi_q\rangle=\sum_{j\in J}\sqrt{q_j}\,|j,j\rangle .$$
--
--   Then there is a local strategy, i.e. a pair of quantum channels $\mathcal E,\mathcal F:L(\mathbb C^I)\to L(\mathbb C^J)$ given by finite normalized Kraus families, such that
--
--   $$(\mathcal E\otimes\mathcal F\otimes\mathrm{id}_R)(|\psi_p\rangle\langle\psi_p|)=|\phi_q\rangle\langle\phi_q| .$$
--
--   This is the mechanism that makes the parallel repetitions $G_{SC}(p,q)^n$, $n\ge 2$, perfectly winnable once $p^{\otimes n}=q^{\otimes n}\otimes r_n$ is known; stating it for arbitrary index types lets it apply directly to the product registers of a repeated game.
--
--   **Formalization Note** The channels are `LocalStrategy` Kraus families; $R$ is any type with a unique element (e.g. `Unit` or `Fin n → Unit`), and the states are written as coordinate functions on $I\times I\times R$ and $J\times J\times R$.
-- source:
--   Bhattacharyya, Mančinska, Zhao, Quantum interaction can superactivate cheating under parallel repetition, STOC 2027 submission #399, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/399.pdf, p. 15, proof of Theorem 11 (the 'if' direction of the exact conversion criterion), Definition 12

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC

namespace SuperactivatedCheating.StateConversion

/-- Proof of Theorem 11, p. 15 (the "if" direction of the exact conversion criterion), for
arbitrary finite index types: if `p = q ⊗ r` up to a permutation for a probability vector `r`,
then local channels convert `|ψ_p⟩ = Σᵢ √pᵢ |i, i⟩` exactly into `|ϕ_q⟩ = Σⱼ √qⱼ |j, j⟩`
(the referee register `R` is trivial). -/
theorem perfect_strategy_of_factorization {I J R : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Unique R]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : IsProbVec q)
    {d : ℕ} (r : Fin d → ℝ) (hr : IsProbVec r) (h : EqUpToPerm p (vtensor q r)) :
    ∃ S : LocalStrategy I I J J,
      outputState (fun x : I × I × R => if x.1 = x.2.1 then (Real.sqrt (p x.1) : ℂ) else 0) S =
        pureState (fun x : J × J × R => if x.1 = x.2.1 then (Real.sqrt (q x.1) : ℂ) else 0) := by
  sorry

end SuperactivatedCheating.StateConversion
