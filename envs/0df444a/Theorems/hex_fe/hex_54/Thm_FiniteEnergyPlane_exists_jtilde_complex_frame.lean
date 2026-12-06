-- Prove2me | Theorems.hex_fe.hex_54.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame
-- name    : FiniteEnergyPlane.exists_jtilde_complex_frame
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T11:47:18.836602+00:00
-- url     : https://prove2.me/theorems/fe5477ed-c425-5595-a9d8-8a73423dcefc
-- title:
--   A global complex frame of the symplectization adapted to the contact planes
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Liouville form $\lambda_0$, Reeb field $R$ and contact planes $\xi$, let $J$ be a smooth $d\lambda_0$-compatible complex structure on $\xi$, and let $\tilde J$ be the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $\chi_x:\mathbb{R}^4\to\mathbb{C}$ be the complex coordinate of Hryniewicz's global frame of $\xi$ (`xiCoordC`), and $\pi_x v=v-\lambda_0(x)(v)\,R(x)$. Then there are smooth families of real-linear maps $\Phi(y):\mathbb{C}^2\to\mathbb{R}^4$ and $\Psi(y):\mathbb{R}^4\to\mathbb{C}^2$, $y\neq0$, inverse to each other, with
--   $$\Phi(y)(iw)=\tilde J(y)\,\Phi(y)w\qquad(w\in\mathbb{C}^2),$$
--   and a continuous $\sigma:S\to\mathbb{C}$ with $\operatorname{Im}\sigma>0$, such that for $x\in S$ and $v\in T_xS$, writing $\Psi(x)v=(\eta,\zeta)$,
--   $$\eta=i\,\lambda_0(x)(v),\qquad \chi_x(\pi_xv)=\operatorname{Re}\zeta+\operatorname{Im}\zeta\,\sigma(x).$$
--
--   Role: a global trivialization of $(\mathbb{R}^4\setminus\{0\},\tilde J)$ as a complex vector bundle whose coordinates on $TS$ are the Liouville form and an orientation-preserving coordinate of $\xi$; it turns complex-linear algebra along maps into the symplectization into algebra in $\mathbb{C}^2$.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, $\mathbb{C}^2$ is `ℂ × ℂ` with `Complex.I • w` acting on both coordinates. Smooth is `ContDiffOn ℝ ∞` on `{y | y ≠ 0}`; $v\in T_xS$ is `fderiv ℝ H x v = 0`; $\lambda_0(x)(v)$ is `liouville x v`, $\pi_x$ is `piXi H x`, $\chi_x$ is `xiCoordC H x`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A global complex frame of the symplectization `(V 1 \ {0}, J̃)`: a smooth family of real-linear
isomorphisms `Φ y : ℂ × ℂ → V 1` (with smooth inverses `Ψ y`) for `y ≠ 0`, complex linear for
`J̃(y)`. At points `x ∈ S`, on vectors `v` tangent to `S`, the first coordinate of `Ψ x v` is
`i λ₀(x) v`, and the second coordinate `ζ` determines the `ξ`-component of `v`:
`xiCoordC H x (piXi H x v) = Re ζ + Im ζ · σ x` with `σ` continuous on `S` and `Im σ > 0`. -/
theorem exists_jtilde_complex_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)) (σ : V 1 → ℂ),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ContinuousOn σ (energySurface H) ∧ (∀ x ∈ energySurface H, 0 < (σ x).im) ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, fderiv ℝ H x v = 0 →
        (Ψ x v).1 = Complex.I * (liouville x v : ℂ) ∧
        xiCoordC H x (piXi H x v) = ((Ψ x v).2.re : ℂ) + ((Ψ x v).2.im : ℂ) * σ x := by
  sorry

end FiniteEnergyPlane
