-- Prove2me | Theorems.hex_f8.hex_3e.Thm_ReputationExit_lemma_1_discounted
-- name    : ReputationExit.lemma_1_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:12:35.7777+00:00
-- url     : https://prove2.me/theorems/f83ed133-cfa9-554b-84d3-3a5c4991e937
-- title:
--   Lemma 1 at any discount factor: revealing histories carry belief one
-- statement:
--   This is **Lemma 1** of Luo, *Reputation in the Shadow of Exit*, for the game with an arbitrary discount factor $\delta$ (the discounted model of Appendix B.3).
--
--   Let $\mu_0(\omega_R)=p\in(0,1]$, and let $(\sigma,\mu)$ be a sequential equilibrium of the $\delta$-discounted exit game with commitment type $\omega_{c^*}$. Then at every history $h^t$ whose record of long-run actions is not $(c^*,\dots,c^*)$, the belief puts probability one on the rational type:
--   $$\mu(h^t)(\omega_R)=1 .$$
--
--   The commitment type plays $c^*$ in every period, so any history containing another long-run action reveals rationality. Together with Proposition 2, this pins down the value of off-path deviations in the reputation game. The conclusion holds for every value of $\delta$, since the lemma is a consequence of consistency of beliefs alone.
--
--   At $\delta=1$ this is the milestone [lemma_1](p2m:theorem/22da9c68-cf66-5140-ad56-b9c8b0fa5898).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 1, p. 16, and Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Lemma 1, p. 16, for sequential equilibria of the game with an
arbitrary discount factor `δ` (Appendix B.3): at every history whose long-run record is not
`(c*, …, c*)`, the belief on the rational type is one. -/
theorem lemma_1_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (δ : ℝ) (cstar : G.toEnv.C)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ) :
    ∀ h : G.toEnv.History, (∃ yc ∈ h, yc.2 ≠ cstar) → μ h = 1 := by sorry

end ReputationExit
