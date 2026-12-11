-- Prove2me | Theorems.hex_eb.hex_f4.Thm_FiniteEnergyPlane_exists_reebOrbit_frequently_dlambdaEnergy_ball_gt
-- name    : FiniteEnergyPlane.exists_reebOrbit_frequently_dlambdaEnergy_ball_gt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:48:15.652792+00:00
-- url     : https://prove2.me/theorems/ebf4acf4-6cbc-5e72-a118-b5cc579d01f0
-- title:
--   Gradient blow-up of pseudoholomorphic curves on balls keeps the energy of a periodic orbit
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^{2n+2}\setminus\{0\}$.
--
--   Let $u_k$ be finite-energy $\tilde J$-holomorphic curves on the balls $B_{s_k}(\zeta_k)$, $0<s_k\le 1$, with Hofer energy $E(u_k)\le C$. Let $p_k\in B_{s_k}(\zeta_k)$ satisfy
--   $$s_k\,|\nabla u_k(p_k)|\to\infty,\qquad \sup_k\,|p_k-\zeta_k|\,|\nabla u_k(p_k)|<\infty .$$
--   Then there is a periodic Reeb orbit $Q=(x,T_Q)$ on $S$ with $T_Q\le C$ such that for every $\eta>0$ and $\delta>0$
--   $$\int_{B_{s_k}(\zeta_k)\cap B_\delta(\zeta_k)}u_k^*d\lambda>T_Q-\eta\quad\text{for infinitely many }k .$$
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: a gradient blow-up of pseudoholomorphic curves, at a rate fast compared with the size of the domains, carries at least the $d\lambda$-energy of some periodic orbit into arbitrarily small balls around the centers.
--
--   **Formalization Note** Finite-energy curves are `IsFiniteEnergyCurve H J (ball (ζ k) (s k)) (u k)`, Hofer energy is `energy H`, $|\nabla u|$ is `gradNorm H`, the $d\lambda$-energy is `dlambdaEnergy H`, and "infinitely many $k$" is `∃ᶠ k in atTop`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Gradient blow-up inside balls keeps the energy of a periodic orbit. Let `u k` be finite-energy
`J̃`-holomorphic curves on the balls `B(ζ k, s k)`, `0 < s k ≤ 1`, with Hofer energy at most `C`, and let
`p k ∈ B(ζ k, s k)` be points with `s k · |∇(u k)(p k)| → ∞` and `|p k - ζ k| · |∇(u k)(p k)|` bounded.
Then there is a periodic Reeb orbit `Q` with `Q.T ≤ C` such that for every `η > 0` and `δ > 0`, frequently
the `dλ`-energy of `u k` on `B(ζ k, s k) ∩ B(ζ k, δ)` exceeds `Q.T - η`. -/
theorem exists_reebOrbit_frequently_dlambdaEnergy_ball_gt {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V n) (ζ : ℕ → ℂ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball (ζ k) (s k)) (u k)) (C : ℝ)
    (hC : ∀ k, energy H (ball (ζ k) (s k)) (u k) ≤ ENNReal.ofReal C)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (ζ k) (s k))
    (hblow : Tendsto (fun k => s k * gradNorm H (u k) (p k)) atTop atTop)
    (hB : ∃ B : ℝ, ∀ k, ‖p k - ζ k‖ * gradNorm H (u k) (p k) ≤ B) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∀ η > 0, ∀ δ > 0, ∃ᶠ k in atTop,
      ENNReal.ofReal (Q.T - η) < dlambdaEnergy H (ball (ζ k) (s k) ∩ ball (ζ k) δ) (u k) := by
  sorry

end FiniteEnergyPlane
