-- Prove2me | Theorems.hex_f0.hex_5e.Thm_FoundationsML_MultiClass_deep_boosting_objectives_within_constant_factor
-- name    : FoundationsML.MultiClass.deep_boosting_objectives_within_constant_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:43.652983+00:00
-- url     : https://prove2.me/theorems/f05e4082-c598-5f2e-b6a5-bb25d6e6a71d
-- title:
--   Multi-class DeepBoost objectives within a factor $c-1$: $F_{\max}\le F_{\mathrm{sum}},F_{\mathrm{compsum}}\le(c-1)F_{\max}$
-- statement:
--   Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.2) remark that, under mild assumptions, their multi-class DeepBoost objectives are within a constant factor of each other. Their proof is in Appendix D, which is not available. This theorem proves the comparison with the factor $c-1$, where $c$ is the number of classes, under assumptions stated explicitly below.
--
--   **Setting.**
--
--   - $\mathcal Y$ is a finite label set with $c=|\mathcal Y|\ge2$, and $(x_1,y_1),\dots,(x_m,y_m)$ is a sample.
--   - $h_1,\dots,h_N$ are scoring functions $h_j:\mathcal X\times\mathcal Y\to\mathbb R$, and $\Lambda_1,\dots,\Lambda_N$ are penalties.
--   - For $\alpha\in\mathbb R^N$, write $g_\alpha(i,y)=\sum_j\alpha_j\big(h_j(x_i,y_i)-h_j(x_i,y)\big)$ and $R(\alpha)=\sum_j\Lambda_j\alpha_j$.
--   - $\Phi\ge0$ is the surrogate loss.
--
--   The objectives are
--   $$
--   F_{\max}(\alpha)=\frac1m\sum_{i=1}^m\max_{y\ne y_i}\Phi\big(1-g_\alpha(i,y)\big)+R(\alpha),\qquad
--   F_{\mathrm{sum}}(\alpha)=\frac1m\sum_{i=1}^m\sum_{y\ne y_i}\Phi\big(1-g_\alpha(i,y)\big)+R(\alpha).
--   $$
--   When $\Phi=\Phi_1\circ\Phi_2$, the third objective is
--   $$
--   F_{\mathrm{compsum}}(\alpha)=\frac1m\sum_{i=1}^m\Phi_1\Big(\sum_{y\ne y_i}\Phi_2\big(1-g_\alpha(i,y)\big)\Big)+R(\alpha).
--   $$
--
--   **Statement.** Let $\alpha$ satisfy $R(\alpha)\ge0$, which holds for instance when $\alpha\ge0$ and $\Lambda\ge0$.
--
--   1. $F_{\max}(\alpha)\le F_{\mathrm{sum}}(\alpha)\le(c-1)\,F_{\max}(\alpha)$.
--   2. Suppose $\Phi=\Phi_1\circ\Phi_2$, where $\Phi_1$ is non-decreasing and concave on $[0,\infty)$ with $\Phi_1(0)\ge0$, and $\Phi_2\ge0$. Then
--   $$
--   F_{\max}(\alpha)\le F_{\mathrm{compsum}}(\alpha)\le(c-1)\,F_{\max}(\alpha).
--   $$
--
--   The assumptions in item 2 cover the paper's main example $\Phi_1(u)=\log(1+u)$, $\Phi_2(u)=\exp(u+1)$. As a result, minimizing any of the three objectives controls the others up to a factor depending only on the number of classes.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.2, last paragraph: 'in Appendix D, we show that, under some mild assumptions, the objective functions we just discussed are essentially within a constant factor of each other' (objectives F_max, F_sum, F_compsum of Section 3.2; Appendix D not available, assumptions made explicit here: Phi >= 0, nonnegative regularization term, and for F_compsum Phi = Phi_1 o Phi_2 with Phi_1 non-decreasing, concave on [0,inf), Phi_1(0) >= 0, Phi_2 >= 0, as for Phi_1(u) = log(1+u), Phi_2(u) = exp(u+1))

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deep_boosting_objectives_within_constant_factor {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ : ℝ → ℝ) (hΦ0 : ∀ u, 0 ≤ Φ u) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fmax : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) +
        ∑ j, Λ j * α j
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    (∀ α, 0 ≤ ∑ j, Λ j * α j → Fmax α ≤ Fsum α ∧ Fsum α ≤ ((Fintype.card L : ℝ) - 1) * Fmax α) ∧
    (∀ Φ₁ Φ₂ : ℝ → ℝ, Monotone Φ₁ → ConcaveOn ℝ (Set.Ici 0) Φ₁ → 0 ≤ Φ₁ 0 →
      (∀ u, 0 ≤ Φ₂ u) → (∀ u, Φ u = Φ₁ (Φ₂ u)) →
      let Fcompsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
        Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l))) + ∑ j, Λ j * α j
      ∀ α, 0 ≤ ∑ j, Λ j * α j → Fmax α ≤ Fcompsum α ∧
        Fcompsum α ≤ ((Fintype.card L : ℝ) - 1) * Fmax α) := by sorry

end FoundationsML.MultiClass
