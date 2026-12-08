-- Prove2me | Theorems.hex_ec.hex_d9.Thm_FiniteEnergyPlane_finiteDimensional_ker_of_approx
-- name    : FiniteEnergyPlane.finiteDimensional_ker_of_approx
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:58:23.093974+00:00
-- url     : https://prove2.me/theorems/ecd9dc82-0eb4-5a53-be0a-3e885cb50247
-- title:
--   Kernel compactness on a dense subset gives a finite-dimensional kernel
-- statement:
--   Let $E,F$ be real normed spaces, $X\subseteq E$ and $Y\subseteq F$ subspaces and $T:X\to Y$ a continuous linear map. Let $A\subseteq X$ with $X\subseteq\overline A$. Suppose that for every sequence $(a_n)$ in $A$ with $\|a_n\|\le 2$ and $\|Ta_n\|\to 0$ there are a strictly increasing $\varphi$ and $b\in A$ with $Tb=0$ and $a_{\varphi(n)}\to b$. Then $\ker T$ is finite-dimensional.
--
--   Role: abstract step that turns compactness of approximate kernel sequences of smooth data into finite-dimensionality of the kernel of an operator between Sobolev-type completions (Hofer's local disk family, Thm 17); reusable for Fredholm-type arguments.
-- source:
--   Standard functional analysis; cf. H. Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Springer 2011, Chapter 6

import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous linear map `T : X → Y` has a finite-dimensional kernel when `X` lies in the
closure of a set `A ⊆ X` such that every sequence in `A` of norm at most `2` whose images tend to
`0` has a subsequence converging to a point of `A` in the kernel. -/
theorem finiteDimensional_ker_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Submodule ℝ E) (Y : Submodule ℝ F)
    (T : X →L[ℝ] Y) (A : Set E) (hA : A ⊆ X) (hXA : (X : Set E) ⊆ closure A)
    (hcomp : ∀ a : ℕ → E, ∀ ha : ∀ n, a n ∈ A, (∀ n, ‖a n‖ ≤ 2) →
      Tendsto (fun n => ‖(T ⟨a n, hA (ha n)⟩ : F)‖) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : E, ∃ hb : b ∈ A, (T ⟨b, hA hb⟩ : F) = 0 ∧
        Tendsto (fun n => ‖a (φ n) - b‖) atTop (𝓝 0)) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) := by
  sorry

end FiniteEnergyPlane
