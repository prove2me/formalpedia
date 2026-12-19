-- Prove2me | Theorems.hex_eb.hex_85.Thm_ReputationExit_lemma_2_v2
-- name    : ReputationExit.lemma_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:28:32.401993+00:00
-- url     : https://prove2.me/theorems/eb857f01-1fe4-5015-b1ae-42c720d7525b
-- title:
--   Lemma 2 — Markov-perfect long-run actions are supported on zero and the commitment action
-- statement:
--   Assume the standing assumptions, Assumption 1, that $c^*\neq 0$ is a lower Stackelberg action, and $\mu_0(\omega_R)=p\in(0,1]$. In every Markov perfect equilibrium, at every history the rational long-run player's stage strategy is supported on $\{0,c^*\}$.
--
--   Differences from the source:
--   - reading: a full-support prior (p. 9); mu_0(omega_R) = 1 in Section 3.1 → p in (0,1]; reason: as for Lemma 1
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - generalization: the section's standing Assumption 2 and connectedness of N(beta c*) (p. 11, p. 7) → not assumed; reason: the proof on p. 30 uses only Assumption 1 and Proposition 2; the Lean claim specializes to the printed one
--   - encoding: "I also assume by fiat that $c^*\neq 0$, which is assumed throughout the main exposition, so that the commitment type is distinguishable from one playing static Nash" (p. 22) → the explicit hypothesis $c^*\neq 0$; reason: with $c^*=0$ any action $c\neq 0$ reveals rationality and can be valuable, so the support claim fails
--
--   **Formalization Note.** This statement supersedes `ReputationExit.lemma_2`, which allowed $c^*=0$ and was disproved by a two-action example in which the rational type plays $1\notin\{0,c^*\}=\{0\}$ at the root. Nothing else is changed.
-- source:
--   arXiv:2404.18884v8, Lemma 2, p. 16

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Lemma 2, p. 16: in a Markov perfect equilibrium the rational type's
stage strategy is supported on `{0, c*}` at every history.

The commitment action is not the static action: `c* ≠ 0`, as assumed throughout the main exposition of the
source (p. 22). This hypothesis is what distinguishes this statement from the superseded
`ReputationExit.lemma_2`. -/
theorem lemma_2_v2 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hc0 : cstar ≠ G.toEnv.zero)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) :
    ∀ h : G.toEnv.History, (σ.long h).support ⊆ {G.toEnv.zero, cstar} := by sorry

end ReputationExit
