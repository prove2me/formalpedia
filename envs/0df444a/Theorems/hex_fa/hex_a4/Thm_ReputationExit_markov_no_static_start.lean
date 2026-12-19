-- Prove2me | Theorems.hex_fa.hex_a4.Thm_ReputationExit_markov_no_static_start
-- name    : ReputationExit.markov_no_static_start
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:32:39.43107+00:00
-- url     : https://prove2.me/theorems/faa4e16b-cb25-5b56-86bb-95c4fbdf851f
-- title:
--   Theorem 1 outline: $c^*\neq0$ and no Markov equilibrium starts with the static action $0$
-- statement:
--   This is a step in the outline of the proof of **Theorem 1** in Luo, *Reputation in the Shadow of Exit* (pp. 16–17): "Clearly, always playing $0$ cannot be Markov perfect under assumption. To see why, take $\beta=1-\mu_0(\omega_R)$ and fix any $a\in N(\beta c^*)$. Rearranging the incentive compatibility constraint implies $f(a,0)[v(a,0)+\bar V_0]<f(a,c^*)[v(a,c^*)+V_*]$ so the long-run player can strictly profitably deviate by always choosing $c^*$ in any period they were supposed to deterministically play $0$ where $\mu(h^t)(\omega_R)<1$, e.g. the first period." The source also assumes "by fiat that $c^*\neq0$"; here that is derived from the assumptions.
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and satisfying Assumption 1. Let $c^*$ be a lower Stackelberg action, and assume strict $c^*$ incentive compatibility (Assumption 2), all without discounting. Let the prior probability of the rational type be $\mu_0(\omega_R)=p\in(0,1)$. Then:
--
--   1. the commitment action is not the static action: $c^*\neq0$;
--   2. in every Markov perfect equilibrium $(\sigma,\mu)$, the rational type plays $c^*$ for sure in the first period, $\sigma_L(\emptyset)=\delta_{c^*}$; in particular $\sigma_L(\emptyset)\neq\delta_0$, so playing $0$ at the start, and a fortiori always playing $0$, is not Markov perfect.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 3.3, outline of the proof of Theorem 1, pp. 16-17; remark after Assumption 2, p. 11

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, outline of the proof of Theorem 1, pp. 16-17: "Clearly, always playing 0 cannot be Markov perfect under assumption"; the long-run player plays c* in the first period. -/
theorem markov_no_static_start {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cstar ≠ G.toEnv.zero ∧
    ∀ (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ), G.toEnv.IsMarkovPerfect cstar 1 p σ μ →
      σ.long [] = PMF.pure cstar ∧ σ.long [] ≠ PMF.pure G.toEnv.zero := by sorry

end ReputationExit
