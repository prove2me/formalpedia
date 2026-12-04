-- Prove2me | Theorems.hex_ef.hex_bf.Thm_FiniteEnergyPlane_exists_injOn_of_norm_fderivWithin_sub_le
-- name    : FiniteEnergyPlane.exists_injOn_of_norm_fderivWithin_sub_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T20:51:14.211798+00:00
-- url     : https://prove2.me/theorems/efbf505f-2b8c-570e-b2b2-5f37f2f04a4d
-- title:
--   Embeddings of a compact convex set are stable under $C^1$-small perturbations
-- statement:
--   Let $F$ be a finite-dimensional real normed space, $E$ a real normed space, and $s\subset F$ a compact convex set on which derivatives within $s$ are unique (for instance a closed ball). Let $u_0:F\to E$ be $C^1$ on $s$, injective on $s$, and with injective derivative $Du_0(z)$ (taken within $s$) at every $z\in s$.
--
--   Then there is $\delta>0$ such that every map $u:F\to E$ that is differentiable on $s$ and satisfies
--   $$\|u(z)-u_0(z)\|\le\delta,\qquad \|Du(z)-Du_0(z)\|\le\delta\qquad(z\in s)$$
--   is injective on $s$ and has injective derivative (within $s$) at every point of $s$.
--
--   In other words, embeddings of $s$ form an open set for the $C^1$ topology. This is used to show that maps $C^1$-close to an embedded disk are again embedded.
--
--   **Formalization Note** Derivatives are `fderivWithin ℝ · s`, and unique differentiability is `UniqueDiffOn ℝ s`.
-- source:
--   Standard: openness of embeddings in the C^1 topology (see M. W. Hirsch, Differential Topology, Springer GTM 33, 1976, Ch. 2)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set Topology

/-- Embeddings are stable under `C¹`-small perturbations on a compact convex set. Let `s` be a
compact convex set of unique differentiability in a finite-dimensional real normed space and `u₀` a
`C¹` map on `s` that is injective on `s` with injective derivative (within `s`) at every point of `s`.
Then there is `δ > 0` such that every map `u` differentiable on `s` with
`‖u z - u₀ z‖ ≤ δ` and `‖Du(z) - Du₀(z)‖ ≤ δ` on `s` is injective on `s` with injective derivative
at every point of `s`. -/
theorem exists_injOn_of_norm_fderivWithin_sub_le {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set F) (hs : IsCompact s) (hsc : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (u₀ : F → E)
    (hu₀ : ContDiffOn ℝ 1 u₀ s) (hinj : InjOn u₀ s)
    (hd : ∀ z ∈ s, Function.Injective (fderivWithin ℝ u₀ s z)) :
    ∃ δ > 0, ∀ u : F → E, DifferentiableOn ℝ u s →
      (∀ z ∈ s, ‖u z - u₀ z‖ ≤ δ ∧ ‖fderivWithin ℝ u s z - fderivWithin ℝ u₀ s z‖ ≤ δ) →
      InjOn u s ∧ ∀ z ∈ s, Function.Injective (fderivWithin ℝ u s z) := by
  sorry

end FiniteEnergyPlane
