-- Prove2me | Theorems.hex_f4.hex_31.Thm_SelectiveDisclosure_contValue_le_cavU
-- name    : SelectiveDisclosure.contValue_le_cavU
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:16:20.465904+00:00
-- url     : https://prove2.me/theorems/f431254e-973a-5ca4-86bd-5982fd29b9e5
-- title:
--   Adaptive Jensen bound: continuation payoffs are at most the commitment value
-- statement:
--   Let $E$ be an environment with finitely many states and finitely many (at least one) actions, $\sigma^s$ any sender strategy, $t$ a type, and $h$ a sender history. Let $F$ be a bounded function assigning a terminal payoff $F(hs)$ to every full history $hs$. Let $b\in\Delta(\Theta)$ be a belief at $h$. For a continuation $ext$ of experiment-outcome pairs write $b_{ext}$ for the posterior obtained from $b$ by Bayes' rule along $ext$. Suppose that every terminal payoff is at most the commitment value at the corresponding posterior:
--
--   $$
--   F(h\,ext)\;\le\;\operatorname{cav}\bar u(b_{ext})\qquad\text{whenever }b_{ext}\in\Delta(\Theta).
--   $$
--
--   Then, if the sender runs at most $k$ further experiments chosen adaptively by $\sigma^s$ (`addRun`),
--
--   $$
--   \sum_\theta b(\theta)\;\mathbb E\big[F(hs)\,\big|\,\theta,\ \sigma^s\big]\;\le\;\operatorname{cav}\bar u(b).
--   $$
--
--   This is Jensen's inequality along the sender's whole adaptive experimentation. Suppose off-path disclosures are evaluated with honest beliefs, or with skeptical beliefs whose payoff is below $\bar u$ of the sender's posterior. Then no continuation strategy can beat the commitment value at the sender's current belief. This is the bound that makes deviations to other experiments unprofitable in the source's equilibrium constructions (Theorem 1, footnote 10, Theorem 3).
--
--   **Formalization Note.** The posterior $b_{ext}$ is `ext.foldl (fun μ x => postOf μ x.1 x.2) b`; `cavU` and `postOf` are defined in `Definitions.Def_SelectiveDisclosure_cavU`.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8) and the equilibrium constructions of Theorem 1 (pp. 9-10) and footnote 10

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

theorem contValue_le_cavU {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (σs : SenderStrategy Θ) (t k : ℕ) (h : Hist Θ) (F : Hist Θ → ℝ)
    (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hterm : ∀ ext : Hist Θ, ext.foldl (fun μ x => postOf μ x.1 x.2) b ∈ stdSimplex ℝ Θ →
      F (h ++ ext) ≤ E.cavU (ext.foldl (fun μ x => postOf μ x.1 x.2) b)) :
    ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ E.cavU b := by sorry

end SelectiveDisclosure
