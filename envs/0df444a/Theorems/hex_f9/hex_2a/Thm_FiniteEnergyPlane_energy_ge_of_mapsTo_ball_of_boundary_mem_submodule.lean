-- Prove2me | Theorems.hex_f9.hex_2a.Thm_FiniteEnergyPlane_energy_ge_of_mapsTo_ball_of_boundary_mem_submodule
-- name    : FiniteEnergyPlane.energy_ge_of_mapsTo_ball_of_boundary_mem_submodule
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:03:08.188005+00:00
-- url     : https://prove2.me/theorems/f92a3a52-4cec-572d-a104-255268bd92af
-- title:
--   Monotonicity lemma for pseudoholomorphic disks with boundary on a flat totally real subspace
-- statement:
--   Let $F$ be a finite-dimensional real inner product space, $O\subset F$ open, and $J$ a smooth almost complex structure on $O$. Let $L\subset F$ be a linear subspace and $J_0:F\to F$ a linear map such that
--   $$J(y)=J_0\quad\text{for all }y\in O\cap L,\qquad \langle J_0a,b\rangle=0\quad\text{for all }a,b\in L .$$
--   Let $Q\subset O\cap L$ be compact. Then there are $r_0>0$ and $c>0$ with the following property.
--
--   Let $x\in Q$ and $0<r\le r_0$. Let $U\subset\mathbb{C}$ be open with $D\not\subset U$, where $D$ is the closed unit disk and $\mathring D$ the open one. Let $u$ be smooth on $U\cap D$ and $J$-holomorphic on $U\cap\mathring D$, with $u(U\cap\partial D)\subset L$, $u(U\cap D)\subset B_r(x)$, the sets $(U\cap D)\cap u^{-1}(K)$ compact for every compact $K\subset B_r(x)$, and $x\in u(U\cap D)$. Then
--   $$\int_{U\cap\mathring D}\|Du\|^2\ \ge\ c\,r^2 .$$
--
--   Role: the monotonicity (minimal energy) lemma at a totally real boundary in a flat model, where the boundary condition is a linear subspace along which the almost complex structure is constant; the boundary counterpart of `FiniteEnergyPlane.energy_ge_of_mapsTo_ball`.
--
--   **Formalization Note** "Smooth on $U\cap D$" is `ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1)`; $J$-holomorphic means $\partial_s u+J(u)\partial_t u=0$ (`JHolomorphic.IsJHolomorphicOn`); $\|Du\|$ is the operator norm of `fderiv ℝ u z`, and the energy is the lower Lebesgue integral of `ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)`. $B_r(x)$ is the open ball of the norm of $F$.
-- source:
--   Standard (boundary monotonicity for pseudoholomorphic curves with totally real boundary); cf. R. Ye, Gromov's compactness theorem for pseudo holomorphic curves, Trans. AMS 342 (1994)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Monotonicity at a flat totally real boundary. Let `F` be a finite-dimensional real inner product
space, `J` a smooth almost complex structure on an open set `O ⊆ F`, `L ⊆ F` a linear subspace and
`J₀` a linear map with `J y = J₀` for every `y ∈ O ∩ L` and `⟪J₀ a, b⟫ = 0` for all `a, b ∈ L`. Let
`Q ⊆ O ∩ L` be compact. There are `r₀ > 0` and `c > 0` with the following property. Let `x ∈ Q`,
`0 < r ≤ r₀`, and let `U ⊆ ℂ` be open, not containing the whole closed unit disk `D`. Let `u` be smooth
on `U ∩ D`, `J`-holomorphic on `U ∩ D°`, with `u(U ∩ ∂D) ⊆ L`, mapping `U ∩ D` properly into the ball
`B_r(x)`, and with `x` in its image. Then the Dirichlet energy `∫_{U ∩ D°} ‖Du‖²` is at least `c r²`. -/
theorem energy_ge_of_mapsTo_ball_of_boundary_mem_submodule {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (O : Set F)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ F) (J₀ : F →L[ℝ] F)
    (hJL : ∀ y ∈ O, y ∈ L → J y = J₀) (hJ₀L : ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0)
    (Q : Set F) (hQ : IsCompact Q) (hQO : Q ⊆ O) (hQL : ∀ y ∈ Q, y ∈ L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → F,
        ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn J (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ K : Set F, IsCompact K → K ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' K)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
