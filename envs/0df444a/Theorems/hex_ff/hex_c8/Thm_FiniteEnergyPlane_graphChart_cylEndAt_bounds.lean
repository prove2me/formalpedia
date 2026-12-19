-- Prove2me | Theorems.hex_ff.hex_c8.Thm_FiniteEnergyPlane_graphChart_cylEndAt_bounds
-- name    : FiniteEnergyPlane.graphChart_cylEndAt_bounds
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:56:22.069822+00:00
-- url     : https://prove2.me/theorems/ffc8be38-5f6e-5f6a-a509-e7c5f8128069
-- title:
--   Bounded geometry of a graph chart in cylindrical coordinates at a puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $\Gamma_0$ a finite subset of the open unit disk, and let $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ be a graph chart of width $c$ around $(\Gamma_0,u_0)$ in the sense of the definition `FiniteEnergyPlane_GraphChart` (a tubular chart with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle in $e(B_\rho)$, and cylindrical asymptotics at the punctures). Let $z_j\in\Gamma_0$, let $\mathrm{cyl}(s,t)=z_j+e^{-2\pi s}e^{-2\pi i t}$ be the cylindrical coordinates at $z_j$, and put
--   $$F(s,t,b)=\Phi\bigl(\mathrm{cyl}(s,t),\,b\bigr),\qquad N(s,t)=\|F(s,t,0)\|.$$
--   Then there are $S\in\mathbb{R}$ and $r>0$ and, for every $n\in\mathbb{N}$, a constant $C$ such that for all $s\ge S$, $t\in\mathbb{R}$ and $b\in\mathbb{C}$ with $|b|<r$:
--   - $\mathrm{cyl}(s,t)$ lies in the open unit disk and not in $\Gamma_0$, and $F(s,t,b)\neq0$;
--   - $F$ is smooth near $(s,t,b)$ and $\|D^kF(s,t,b)\|\le C\,N(s,t)$ for $0\le k\le n$;
--   - $N(s,t)\le C\,\|F(s,t,b)\|$;
--   - $N(s,t)\,\|v\|\le C\,\|DF(s,t,b)\,v\|$ for all $v\in\mathbb{R}\times\mathbb{R}\times\mathbb{C}$.
--
--   Role: after division by $\|\Phi(\mathrm{cyl}(s,t),0)\|$ the graph chart has uniformly bounded derivatives and a uniformly bounded inverse derivative along the end at a puncture; used for the estimates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ` and `(Γ₀ : Set ℂ) ⊆ ball 0 1`; $\mathrm{cyl}(s,t)$ is `cylEndAt w₀ s t`; $F$ is `fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)`; "smooth near" is `ContDiffAt ℝ ∞`, $D^k$ is `iteratedFDeriv ℝ k` and $D$ is `fderiv ℝ` (max norms on products). The order of quantifiers is `∃ S, ∃ r > 0, ∀ n, ∃ C, ∀ s ≥ S, ∀ t, ∀ b ∈ ball 0 r, …`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15); cylindrical coordinates at the punctures

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a graph chart in cylindrical coordinates
at a puncture. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)`, `w₀ ∈ Γ₀`, and
`F (s, t, b) = Φ (cylEndAt w₀ s t, b)`, `N (s, t) = ‖F (s, t, 0)‖`. There are `S` and `r > 0` and,
for every order `n`, a constant `C` such that for `s ≥ S`, all `t` and `|b| < r`:
`cylEndAt w₀ s t` lies in the open unit disk off `Γ₀`, `F (s, t, b) ≠ 0`, `F` is smooth at
`(s, t, b)`, `‖D^k F (s, t, b)‖ ≤ C N (s, t)` for `k ≤ n`, `N (s, t) ≤ C ‖F (s, t, b)‖`, and
`N (s, t) ‖v‖ ≤ C ‖DF (s, t, b) v‖`. -/
theorem graphChart_cylEndAt_bounds (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ S : ℝ, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖ := by
  sorry

end FiniteEnergyPlane
