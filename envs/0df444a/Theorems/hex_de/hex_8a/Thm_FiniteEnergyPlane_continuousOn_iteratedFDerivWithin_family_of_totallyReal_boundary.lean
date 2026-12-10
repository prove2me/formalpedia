-- Prove2me | Theorems.hex_de.hex_8a.Thm_FiniteEnergyPlane_continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary
-- name    : FiniteEnergyPlane.continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:24.221372+00:00
-- url     : https://prove2.me/theorems/de8a3797-68c6-55fc-a996-ee848d74ccf3
-- title:
--   Continuous dependence of all derivatives for families of holomorphic disks with totally real boundary
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces, $D\subset\mathbb{C}$ the open unit disk and $\bar D$ the closed unit disk. Let $J$ be a smooth almost complex structure on an open set $O\subseteq E$. Let $f:F\to E$ be smooth, injective and with injective derivative on an open set $U\subseteq F$, and let $K\subseteq U$ be compact such that $Df(y)F$ and $J(f(y))Df(y)F$ are complementary subspaces of $E$ for every $y\in K$.
--
--   Let $I$ be a subset of a pseudometric space $P$ and $u:P\times\mathbb{C}\to E$ a map such that $u$ and $(\tau,z)\mapsto D_zu(\tau,z)$ are continuous on $I\times\bar D$ and, for every $\tau\in I$, the map $u_\tau=u(\tau,\cdot)$
--
--   * is $C^1$ on $\bar D$ with values in $O$;
--   * is $J$-holomorphic on $D$;
--   * satisfies $u_\tau(z)\in f(K)$ for every $z$ with $|z|=1$.
--
--   Then for every $a\in\mathbb{N}$ the map $(\tau,z)\mapsto D_z^au_\tau(z)$ is continuous on $I\times\bar D$.
--
--   Role: for holomorphic disks with totally real boundary, continuity of a family in the $C^1$ topology on the closed disk implies continuity in the $C^\infty$ topology, for an arbitrary metric parameter space.
--
--   **Formalization Note** Almost complex structures are `JHolomorphic.IsAlmostComplexOn J O` (open $O$, $J$ smooth on $O$, $J^2=-1$); $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`; complementarity is `IsCompl` of `LinearMap.range (fderiv ℝ f y)` and its image under `J (f y)`; derivatives on $\bar D$ are derivatives within `closedBall 0 1`. $D_z^a$ is `iteratedFDerivWithin ℝ a · (closedBall 0 1)`. Each $u_\tau$ is in fact smooth on $\bar D$, so $D_z^a u_\tau$ is its true derivative of order $a$.
-- source:
--   Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Continuous dependence of all derivatives in a family of holomorphic disks. Let `J` be an almost
complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open
`U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u τ`,
`τ ∈ I`, be a family of maps of the closed unit disk `D` into `O`, `C¹` on `D`, `J`-holomorphic on the
open disk and mapping the unit circle into `f(K)`, such that `u` and its `z`-derivative within `D` are
continuous on `I × D`. Then the `z`-derivatives within `D` of every order are continuous on `I × D`. -/
theorem continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [PseudoMetricSpace P]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set P) (u : P × ℂ → E) (hu : ContinuousOn u (I ×ˢ closedBall 0 1))
    (hu1 : ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => u (τ, z)) (closedBall 0 1))
    (hu' : ContinuousOn (fun p : P × ℂ => fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1))
    (hmaps : Set.MapsTo u (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => u (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, u (τ, z) ∈ f '' K) (a : ℕ) :
    ContinuousOn (fun p : P × ℂ =>
      iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
