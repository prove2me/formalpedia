-- Prove2me | Theorems.hex_e5.hex_8d.Thm_SelectiveDisclosure_usc_cav_attained
-- name    : SelectiveDisclosure.usc_cav_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:22:52.384742+00:00
-- url     : https://prove2.me/theorems/e58d9a63-034c-5c13-9408-eb3d039fa696
-- title:
--   Concavification of a bounded usc function is attained by a finite split
-- statement:
--   Let $\Theta$ be a finite set and let $\Delta(\Theta)\subseteq\mathbb R^\Theta$ be the probability simplex. Let $W:\mathbb R^\Theta\to\mathbb R$ be upper semicontinuous on $\Delta(\Theta)$ and bounded there, $|W(\mu)|\le C$ for all $\mu\in\Delta(\Theta)$. Fix $\mu\in\Delta(\Theta)$.
--
--   Then there is a **finite split** of $\mu$: weights $w_1,\dots,w_k\ge 0$ with $\sum_i w_i=1$ and beliefs $b_1,\dots,b_k\in\Delta(\Theta)$ with $\sum_i w_i b_i=\mu$, such that
--
--   1. for every other finite split $(w'_j,b'_j)_{j\in\iota}$ of $\mu$ (finite index type $\iota$),
--   $$\sum_j w'_j\,W(b'_j)\;\le\;\sum_i w_i\,W(b_i);$$
--   2. for every experiment $e:\Theta\to\Delta(\mathbb N)$ (countably many outcomes), writing $P(s)=\sum_\theta \mu(\theta)e(s\mid\theta)$ and $\mu_s$ for the Bayes posterior after outcome $s$,
--   $$\sum_{s\in\mathbb N} P(s)\,W(\mu_s)\;\le\;\sum_i w_i\,W(b_i).$$
--
--   In words, the concavification $\operatorname{cav}W(\mu)$ of a bounded upper semicontinuous function is attained by a finite split, and no experiment does better. This is the attainment step needed when an equilibrium continuation value $W$ is only upper semicontinuous in the interim belief: the sender's optimal initial experiment exists and is finite.
--
--   **Formalization Note** Posteriors of zero-probability outcomes are the zero vector (`postOf`), and their terms vanish because they are multiplied by $P(s)=0$.
-- source:
--   Standard (Carathéodory's theorem + compactness); used for arXiv:2601.05914v1, Theorem 3 (p. 13) and Appendix G

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

/-- The concavification of a bounded upper semicontinuous function `W` on the simplex is attained
by a finite split of `μ`, which dominates every finite split and every experiment. -/
theorem usc_cav_attained {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (W : (Θ → ℝ) → ℝ)
    (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ))
    (C : ℝ) (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (b : Fin k → Θ → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, b i ∈ stdSimplex ℝ Θ) ∧
      (∀ θ, ∑ i, w i * b i θ = μ θ) ∧
      (∀ (ι : Type*) [Fintype ι] (w' : ι → ℝ) (b' : ι → Θ → ℝ), (∀ i, 0 ≤ w' i) →
        ∑ i, w' i = 1 → (∀ i, b' i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w' i * b' i θ = μ θ) →
        ∑ i, w' i * W (b' i) ≤ ∑ i, w i * W (b i)) ∧
      (∀ e : Experiment Θ,
        ∑' s, (∑ θ, μ θ * (e θ s).toReal) * W (postOf μ e s) ≤ ∑ i, w i * W (b i)) := by sorry

end SelectiveDisclosure
