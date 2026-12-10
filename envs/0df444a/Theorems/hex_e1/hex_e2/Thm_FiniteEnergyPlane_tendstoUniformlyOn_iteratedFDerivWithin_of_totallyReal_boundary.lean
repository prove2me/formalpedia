-- Prove2me | Theorems.hex_e1.hex_e2.Thm_FiniteEnergyPlane_tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:29.889165+00:00
-- url     : https://prove2.me/theorems/e1e2f867-75ac-569d-9e47-8a30fd0e6b82
-- title:
--   Uniform convergence of holomorphic disks with totally real boundary and bounded gradient is smooth convergence
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces, $D\subset\mathbb{C}$ the open unit disk and $\bar D$ the closed unit disk. Let $J$ be a smooth almost complex structure on an open set $O\subseteq E$. Let $f:F\to E$ be smooth, injective and with injective derivative on an open set $U\subseteq F$, and let $K\subseteq U$ be compact such that $Df(y)F$ and $J(f(y))Df(y)F$ are complementary subspaces of $E$ for every $y\in K$.
--
--   Let $u_\nu:\bar D\to O$, $\nu\in\mathbb{N}$, be $C^1$ on $\bar D$, $J$-holomorphic on $D$, with $u_\nu(z)\in f(K)$ for $|z|=1$ and $\|Du_\nu\|\le C$ on $D$. Suppose that $u_\nu\to v$ uniformly on $\bar D$, with $v(\bar D)\subseteq O$.
--
--   Then $v$ is $C^\infty$ on $\bar D$, and for every $m\in\mathbb{N}$
--   $$D^mu_\nu\to D^mv\quad\text{uniformly on }\bar D .$$
--
--   Role: on the space of holomorphic disks with totally real boundary and bounded gradient, the $C^0$ and the $C^\infty$ topologies on the closed disk agree.
--
--   **Formalization Note** Almost complex structures are `JHolomorphic.IsAlmostComplexOn J O` (open $O$, $J$ smooth on $O$, $J^2=-1$); $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`; complementarity is `IsCompl` of `LinearMap.range (fderiv ℝ f y)` and its image under `J (f y)`; derivatives on $\bar D$ are derivatives within `closedBall 0 1`. $D^m$ is `iteratedFDerivWithin ℝ m · (closedBall 0 1)`; the full sequence converges, not only a subsequence.
-- source:
--   Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform convergence implies `C^∞` convergence on the closed disk. Let `J` be an almost complex structure on an
open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, with `K ⊆ U` compact and
`Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u ν` be maps of the closed unit disk `D` into `O`, `C¹` on
`D`, `J`-holomorphic on the open disk with `‖Du ν‖ ≤ C` there, mapping the unit circle into `f(K)`, and converging
uniformly on `D` to a map `v` with values in `O`. Then `v` is smooth on `D`, and for every `m` the `m`-th derivatives
of `u ν` within `D` converge uniformly on `D` to that of `v`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (u : ℕ → ℂ → E) (v : ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (closedBall 0 1) O)
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1, u ν z ∈ f '' K)
    (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C) (m : ℕ) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
    TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1))
      (iteratedFDerivWithin ℝ m v (closedBall 0 1)) atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
