-- Prove2me | Theorems.hex_f8.hex_7c.Thm_FiniteEnergyPlane_exists_uniform_tame_of_contDiff_family
-- name    : FiniteEnergyPlane.exists_uniform_tame_of_contDiff_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:03:57.24041+00:00
-- url     : https://prove2.me/theorems/f87c95ae-3356-5a7f-a95b-8a09402dd8f6
-- title:
--   Uniform tameness of a smooth family of compatible structures on the contact planes
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped, and let $(p,q)\mapsto J_p(q)$ be a smooth map from $\Lambda\times\mathbb R^{2n+2}$ to the endomorphisms of $\mathbb R^{2n+2}$, where $\Lambda$ is a normed space, possibly infinite-dimensional. Suppose $J_{p_0}$ is a compatible complex structure on $\xi$. Then there are $m>0$, $B$ and $b>0$ with
--   $$m\|y\|^2\le\omega_0(y,J_p(q)y),\qquad\|J_p(q)y\|\le B\|y\|$$
--   for all $\|p-p_0\|<b$, $q\in S$ and $y\in\xi_q$.
--
--   **Role.** Gives constants for a whole neighbourhood of parameters, for estimates that must be uniform in the almost complex structure.
--
--   **Formalization note.** Only $J_{p_0}$ is assumed compatible.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `S = H⁻¹(1)` be strictly star-shaped and `J` a smooth family `p ↦ J p` with `J p₀` a compatible complex
structure on `ξ`. There are `m > 0`, `B` and `b > 0` such that for `‖p - p₀‖ < b`, `q ∈ S` and `y ∈ ξ_q`,
`m ‖y‖² ≤ ω₀(y, J p q y)` and `‖J p q y‖ ≤ B ‖y‖`. -/
theorem exists_uniform_tame_of_contDiff_family {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hp₀ : IsCompatibleXiStructure H (J p₀)) :
    ∃ m B b : ℝ, 0 < m ∧ 0 < b ∧ ∀ p : Λ, ‖p - p₀‖ < b → ∀ x ∈ energySurface H, ∀ y : V n,
      IsInXi H x y → m * ‖y‖ ^ 2 ≤ omega0 y (J p x y) ∧ ‖J p x y‖ ≤ B * ‖y‖ := by
  sorry

end FiniteEnergyPlane
