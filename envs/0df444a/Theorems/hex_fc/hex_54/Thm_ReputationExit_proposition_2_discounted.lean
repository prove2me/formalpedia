-- Prove2me | Theorems.hex_fc.hex_54.Thm_ReputationExit_proposition_2_discounted
-- name    : ReputationExit.proposition_2_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:06:30.77154+00:00
-- url     : https://prove2.me/theorems/fc54d093-9575-5b50-8e8b-7a1e5e3d56f9
-- title:
--   Proposition 2 at a fixed discount factor: Markov payoffs under complete information
-- statement:
--   This is **Proposition 2** (Markov payoffs under complete information) of Luo, *Reputation in the Shadow of Exit*, at an arbitrary fixed discount factor $\delta\in(0,1]$ (the discounted model of Appendix B.3).
--
--   Suppose the long-run player is known to be rational, $\mu_0(\omega_R)=1$. Let $G$ be a stage game satisfying the standing assumptions and Assumption 1, and fix $\delta\in(0,1]$. Then Markov perfect equilibria exist, and the rational type's Markov equilibrium payoffs span exactly the interval of static Nash payoffs at $0$:
--   $$[\underline U^M(\delta),\,\bar U^M(\delta)]=[\underline V_0(\delta),\,\bar V_0(\delta)].$$
--   Here $\underline V_0(\delta)$ and $\bar V_0(\delta)$ are the smallest and largest values of
--   $$\frac{\mathbb E_\alpha[f(a,0)\,v(a,0)]}{1-\delta\,\mathbb E_\alpha[f(a,0)]}$$
--   over $\alpha\in N(0)$.
--
--   So under complete information the Markov restriction holds the long-run player to repeated static play, at every discount factor. At $\delta=1$ this is the milestone [proposition_2_v2](p2m:theorem/8ca964fa-5b51-53a5-a316-7bc5d73d881d).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 2 , p. 12 (proof in Appendix), and Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Proposition 2, p. 12, at a fixed discount factor (Appendix B.3). -/
theorem proposition_2_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C) :
    (G.toEnv.markovPayoffs cstar δ 1).Nonempty ∧
      Set.Icc (G.toEnv.lowerMarkov cstar δ 1) (G.toEnv.upperMarkov cstar δ 1) =
        Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ) := by sorry

end ReputationExit
