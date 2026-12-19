-- Prove2me | Theorems.hex_de.hex_7f.Thm_FiniteEnergyPlane_exists_fibre_coordinates_of_close_graphChart
-- name    : FiniteEnergyPlane.exists_fibre_coordinates_of_close_graphChart
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T15:28:21.09543+00:00
-- url     : https://prove2.me/theorems/de7fb700-a75d-5a75-bc62-7ceddfd99a6d
-- title:
--   Fibre coordinates of maps close to the zero section of a graph chart
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped and let $\Phi:\mathbb C\times\mathbb C\to\mathbb R^4$ be a graph chart of width $c$ around the punctured disk $(\Gamma_0,u_0)$, with $\Gamma_0$ a finite subset of the open unit disk $D$. Let $w(z)=\prod_{q\in\Gamma_0}|z-q|$, $\beta>0$ and $K\in\mathbb R$.
--
--   There are $s_0>0$ and $K'$, and for every $\kappa>0$ there is $\kappa_1>0$, such that the following holds. Let $U:\mathbb C\to\mathbb R^4$ be smooth on $\bar D\setminus\Gamma_0$ with, on $D\setminus\Gamma_0$,
--   $$|U-u_0|\le\kappa_1w^\beta|u_0|,\qquad w\|DU-Du_0\|\le\kappa_1w^\beta|u_0|,\qquad w^k\|D^kU\|\le K|u_0|\quad(k\le3).$$
--   Then there are $\pi,b:\mathbb C\to\mathbb C$, smooth on $\bar D\setminus\Gamma_0$, such that for every $z\in\bar D\setminus\Gamma_0$:
--
--   - $|b(z)|<c$ and $\Phi(\pi(z),b(z))=U(z)$;
--   - if $\Phi(\zeta,y)=U(z)$ with $|\zeta-z|\le s_0w(z)$ and $|y|\le s_0$, then $\zeta=\pi(z)$ and $y=b(z)$;
--
--   and on $D\setminus\Gamma_0$
--   $$|\pi(z)-z|\le\kappa w,\quad\|D\pi-\mathrm{id}\|\le\kappa,\quad|b|\le\kappa w^\beta,\quad w\|Db\|\le\kappa w^\beta,$$
--   $$w^k\|D^k\pi\|\le K'w,\qquad w^k\|D^kb\|\le K'\qquad(1\le k\le3).$$
--
--   Role: writes a punctured disk near $u_0$ in the coordinates of the tubular chart, uniformly up to the punctures and the boundary. Used for `FiniteEnergyPlane.exists_graph_param_of_close_graphChart`.
--
--   **Formalization Note** The map $\pi$ is called `pr`. $D^k$ is `iteratedFDeriv ℝ k`, $w^\beta$ is a real power. $s_0$ and $K'$ do not depend on $\kappa$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: fibre coordinates of a map close to the zero section of a graph chart.
Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)`, `w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. There are `s₀ > 0` and `K'`, and for
every `κ > 0` a `κ₁ > 0`, such that for every `U`, smooth on the closed unit disk minus `Γ₀`, with `‖U - u₀‖` and `w ‖DU - Du₀‖` at
most `κ₁ w ^ β ‖u₀‖` and `w ^ k ‖D^k U‖ ≤ K ‖u₀‖` for `k ≤ 3` on the punctured open disk, there are `pr, b : ℂ → ℂ`, smooth on the
closed disk minus `Γ₀`, with `‖b‖ < c` and `Φ (pr z, b z) = U z`, where `(pr z, b z)` is the only preimage `(ζ, y)` of `U z` with
`‖ζ - z‖ ≤ s₀ w(z)` and `‖y‖ ≤ s₀`. On the punctured open disk `‖pr - id‖ ≤ κ w`, `‖D pr - id‖ ≤ κ`, `‖b‖ ≤ κ w ^ β`,
`w ‖Db‖ ≤ κ w ^ β`, `w ^ k ‖D^k pr‖ ≤ K' w` and `w ^ k ‖D^k b‖ ≤ K'` for `1 ≤ k ≤ 3`. -/
theorem exists_fibre_coordinates_of_close_graphChart (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ s₀ > 0, ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      ∃ pr b : ℂ → ℂ, ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖b z‖ < c ∧ Φ (pr z, b z) = U z ∧
          ∀ ζ y : ℂ, ‖ζ - z‖ ≤ s₀ * cylWeight Γ₀ z → ‖y‖ ≤ s₀ → Φ (ζ, y) = U z →
            ζ = pr z ∧ y = b z) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
          ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ ∧
          ‖b z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ * cylWeight Γ₀ z ^ β) ∧
        ∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K' * cylWeight Γ₀ z ∧
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
