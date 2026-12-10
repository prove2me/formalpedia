-- Prove2me | Theorems.hex_fd.hex_d2.Thm_FiniteEnergyPlane_contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary
-- name    : FiniteEnergyPlane.contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:13.530042+00:00
-- url     : https://prove2.me/theorems/fdd2055f-17c3-556f-8f2c-e42a077947eb
-- title:
--   Joint smoothness up to the boundary of a family of holomorphic disks that is smooth in the parameter
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces, $D\subset\mathbb{C}$ the open unit disk and $\bar D$ the closed unit disk. Let $J$ be a smooth almost complex structure on an open set $O\subseteq E$. Let $f:F\to E$ be smooth, injective and with injective derivative on an open set $U\subseteq F$, and let $K\subseteq U$ be compact such that $Df(y)F$ and $J(f(y))Df(y)F$ are complementary subspaces of $E$ for every $y\in K$.
--
--   Let $I\subseteq\mathbb{R}$ be open and $w_k:\mathbb{R}\times\mathbb{C}\to E$, $k\in\mathbb{N}$, maps such that for every $k$:
--
--   * $w_k$ is continuous on $I\times\bar D$;
--   * $w_k(\tau,\cdot)$ is $C^1$ on $\bar D$ for every $\tau\in I$, and $(\tau,z)\mapsto D_zw_k(\tau,z)$ is continuous on $I\times\bar D$;
--   * $\partial_\tau w_k=w_{k+1}$ on $I\times\bar D$.
--
--   Assume that for every $\tau\in I$ the map $u_\tau=w_0(\tau,\cdot)$ has values in $O$ on $\bar D$, is $J$-holomorphic on $D$, and satisfies $u_\tau(z)\in f(K)$ for $|z|=1$. Then $(\tau,z)\mapsto u_\tau(z)$ is of class $C^n$ on $I\times\bar D$ for every $n\in\mathbb{N}$.
--
--   Role: a family of holomorphic disks with totally real boundary whose parameter derivatives exist and are $C^1$ on the closed disk is jointly smooth up to the boundary.
--
--   **Formalization Note** Almost complex structures are `JHolomorphic.IsAlmostComplexOn J O` (open $O$, $J$ smooth on $O$, $J^2=-1$); $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`; complementarity is `IsCompl` of `LinearMap.range (fderiv ℝ f y)` and its image under `J (f y)`; derivatives on $\bar D$ are derivatives within `closedBall 0 1`. $\partial_\tau$ is `HasDerivAt`, and the conclusion is `ContDiffOn ℝ n (w 0) (I ×ˢ closedBall 0 1)`.
-- source:
--   Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Joint smoothness of a family of holomorphic disks with totally real boundary. Let `J` be an almost
complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open
`U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `I ⊆ ℝ` be open
and `w k : ℝ × ℂ → E` maps with `∂(w k)/∂τ = w (k+1)` on `I × D` (`D` the closed unit disk), each continuous
on `I × D` with `C¹` slices on `D` whose derivative within `D` is continuous on `I × D`. If every
`w 0 (τ, ·)` takes values in `O`, is `J`-holomorphic on the open disk and maps the unit circle into `f(K)`,
then `w 0` is `Cⁿ` on `I × D` for every `n`. -/
theorem contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set ℝ) (hI : IsOpen I) (w : ℕ → ℝ × ℂ → E)
    (hw : ∀ k, ContinuousOn (w k) (I ×ˢ closedBall 0 1))
    (hw1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) (closedBall 0 1))
    (hw' : ∀ k, ContinuousOn (fun p : ℝ × ℂ =>
      fderivWithin ℝ (fun z => w k (p.1, z)) (closedBall 0 1) p.2) (I ×ˢ closedBall 0 1))
    (hder : ∀ k, ∀ p ∈ I ×ˢ closedBall (0 : ℂ) 1,
      HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1)
    (hmaps : Set.MapsTo (w 0) (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => w 0 (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, w 0 (τ, z) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (w 0) (I ×ˢ closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
