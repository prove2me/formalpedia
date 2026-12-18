-- Prove2me | Theorems.hex_f3.hex_6a.Thm_Nemytskii_exists_contDiffOn_lp_superposition_affine
-- name    : Nemytskii.exists_contDiffOn_lp_superposition_affine
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:22:47.199927+00:00
-- url     : https://prove2.me/theorems/f36a28cd-2457-5834-939a-55f6ba5589d1
-- title:
--   $C^1$ superposition operators into $L^4$ of an infinite measure, affine in an $L^4$ variable
-- statement:
--   Let $\alpha$ be a separable metric space with its Borel $\sigma$-algebra, $\mu$ a measure on $\alpha$ and $\Omega\subseteq\alpha$ open with $\mu(\alpha\setminus\Omega)=0$ ($\mu$ may have infinite mass). Let $\Lambda$, $Y$ be real normed spaces and $E,E',F$ finite-dimensional real normed spaces. Let $\iota:Y\to E^{\alpha}$ be linear such that, for some $C$ and all $y$, $\iota y$ is continuous on $\Omega$, $\sup_{\Omega}|\iota y|\le C\|y\|$ and $\|\iota y\|_{L^4(\mu)}\le C\|y\|$, and let $\kappa:Y\to L^4(\mu;E')$ be continuous linear.
--
--   Let $F:\Lambda\times\alpha\times E\times E'\to F$, $p_0\in\Lambda$, $r,c>0$ and $K$ be such that, for $p\in B(p_0,r)$, $z\in\Omega$, $a\in B(0,c)$, $q,q'\in E'$:
--   - $(z,a,q)\mapsto F(p,z,a,q)$ is continuous on $\Omega\times B(0,c)\times E'$;
--   - $(p,a,q)\mapsto F(p,z,a,q)$ is $C^3$ on $B(p_0,r)\times B(0,c)\times E'$, and its derivatives of order $k\le3$ have norm at most $K(1+|q|)$;
--   - $F(p,z,a,q+q')=F(p,z,a,q)+F(p,z,a,q')-F(p,z,a,0)$.
--
--   Then there are $\varepsilon>0$ and $T:\Lambda\times Y\to L^4(\mu;F)$ of class $C^1$ on $B(p_0,r)\times B(0,\varepsilon)$ with
--   $$T(p,y)(z)=F\bigl(p,z,(\iota y)(z),(\kappa y)(z)\bigr)-F(p,z,0,0)\quad\text{for }\mu\text{-a.e. }z,$$
--   for all $(p,y)\in B(p_0,r)\times B(0,\varepsilon)$.
--
--   Role: differentiability of nonlinear elliptic operators between weighted Sobolev spaces on noncompact domains (cylindrical ends), where bounded functions are not integrable and only the difference to a fixed background term lies in $L^4$; the parameter $p$ ranges over a ball in an arbitrary normed space.
--
--   **Formalization Note** The measure space has `[PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]`, and `μ Ωᶜ = 0`. The map $\iota$ is `ι : Y →ₗ[ℝ] (α → E)`, $\kappa$ is `κ : Y →L[ℝ] Lp E' 4 μ`, and $F$ is curried as `F : Λ → α → E → E' → F'`. Derivatives are `iteratedFDeriv ℝ k` of `fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2`; the $L^4$ bound is `eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖)`. All types are in `Type`.
-- source:
--   Standard (Nemytskii / superposition operators, cf. Appell–Zabrejko, Nonlinear Superposition Operators, Cambridge 1990, Ch. 3); parametric affine version for weighted $L^4$ spaces

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴` of a possibly infinite measure, affine in an `L⁴`
variable.** Let `μ` be a measure on a separable metric space `α`, carried by an open set `Ω`.
Let `ι` be a linear map from a normed space `Y` to functions `α → E`, continuous on `Ω`, with
`sup_Ω ‖ι y‖ ≤ C ‖y‖` and `‖ι y‖_{L⁴(μ)} ≤ C ‖y‖`, and let `κ : Y → L⁴(μ; E')` be a continuous
linear map. Let `F : Λ → α → E → E' → F'` (finite-dimensional `E, E', F'`, normed `Λ`) be, on
`B(p₀, r) × Ω × B(0, c) × E'`: continuous in `(z, a, q)`, `C³` in `(p, a, q)` with `k`-th
derivatives (`k ≤ 3`) bounded by `K (1 + ‖q‖)` uniformly in `z`, and affine in `q`.
Then there is `ε > 0` such that `(p, y) ↦ [z ↦ F p z (ι y z) (κ y z) - F p z 0 0] ∈ L⁴(μ; F')` is
well defined and `C¹` on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_affine
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α) (hΩ : IsOpen Ω)
    (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (κ : Y →L[ℝ] Lp E' 4 μ)
    (F : Λ → α → E → E' → F') (p₀ : Λ) (r c K : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E × E' => F p w.1 w.2.1 w.2.2) (Ω ×ˢ (ball (0 : E) c ×ˢ univ)))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ univ)))
    (haff : ∀ p ∈ ball p₀ r, ∀ z ∈ Ω, ∀ a ∈ ball (0 : E) c, ∀ q q' : E',
      F p z a (q + q') = F p z a q + F p z a q' - F p z a 0)
    (hbd : ∀ k ≤ 3, ∀ z ∈ Ω, ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : E) c, ∀ q : E',
      ‖iteratedFDeriv ℝ k (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (p, a, q)‖ ≤
        K * (1 + ‖q‖)) :
    ∃ ε > 0, ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ,
        T w z = F w.1 z (ι w.2 z) (κ w.2 z) - F w.1 z 0 0 := by
  sorry

end Nemytskii
