-- Prove2me | solution 1 for MagnitudeTope.chain_split
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:33:15.441323+00:00
-- url     : https://prove2.me/submissions/4eab11d0-f165-4366-b721-67d09eaf8551

-- Sol generated from Geometry/MagnitudeTopeGraphs.lean
import Mathlib
import Definitions.hex_9c.hex_b5.Def_Geometry_MagnitudeTopeGraphs
import Theorems.hex_2f.hex_0b.Thm_MagnitudeTope_delta2_range_eq_top
/-
# Magnitude homology of tope graphs

This file develops, from scratch, a chain of results around the magnitude homology of
*tope graphs* of real hyperplane arrangements, following the theme of the paper
"Magnitude homology of tope graphs".

The development is organised as a strictly increasing chain of results, each one using
the previous ones:

1. **The coordinate (Boolean) arrangement.** For the real arrangement of the `n`
   coordinate hyperplanes `{x : xᵢ = 0}` in `ℝⁿ`, the chambers (topes) are indexed by
   subsets `s ⊆ Fin n` (the set of coordinates that are positive). We prove that these
   chambers are nonempty, convex, pairwise disjoint, avoid all hyperplanes, and — the key
   combinatorial fact — that the set of hyperplanes *separating* two chambers is exactly
   the symmetric difference of the indexing sets.

2. **The tope graph.** Two topes are adjacent when exactly one hyperplane separates them.
   We prove that the graph distance of the resulting tope graph is exactly the number of
   separating hyperplanes, `dist s t = |s Δ t|`, and deduce connectivity.

3. **Magnitude chains in low degree.** For an arbitrary connected simple graph `G` we
   introduce the magnitude chain generators in degrees 1 and 2 and the magnitude
   differential `δ₂`, and prove:
   * `Gen2` is empty in lengths `< 2` (chains are "long"),
   * hence `MH_{1,1}(G)` is the free abelian group on the ordered edges of `G`,
   * `δ₂` is surjective in every length `ℓ ≥ 2`, hence `MH_{1,ℓ}(G) = 0`.
   The last statement is the degree-1 case of *diagonality*, which the paper establishes
   in all degrees for tope graphs.

4. **Diagonal cycles in bidegree (2,2).** The ordered edges of `G` embed into the cycles
   `ker δ₂` in length 2 via `(x,y) ↦ (x,y,x)`.

5. **Application to the tope graph.** Combining everything: for the coordinate
   arrangement in `ℝⁿ` the tope graph is connected, `MH_{1,1}` is free of rank `2ⁿ · n`,
   `MH_{1,ℓ} = 0` for `ℓ ≥ 2`, and the group of `(2,2)`-cycles is nontrivial for `n ≥ 1`.
   We also count the chain groups: `MC_{1,ℓ}` has rank `2ⁿ · C(n,ℓ)` and `MC_{2,2}` has
   rank `2ⁿ · n²`, and we exhibit the splitting
   `MH_{2,2} ⊕ ℤ^{2ⁿ·C(n,2)} ≅ ℤ^{2ⁿ·n²}` — i.e. `MH_{2,2}` has rank `2ⁿ · n(n+1)/2`,
   which is `2ⁿ` times the value at `2` of the Hilbert function of a polynomial ring in
   `n` variables, as predicted by the Stanley–Reisner description.

6. **The Coxeter picture.** The coordinate arrangement is the reflection arrangement of
   the Coxeter group `(ℤ/2)ⁿ` (type `A₁ⁿ`). We prove that graph isomorphisms are
   isometries, that the tope graph is isomorphic to the Cayley graph of `(ℤ/2)ⁿ` with
   respect to its Coxeter generators, and transport all the magnitude homology
   computations of stage 5 to that Cayley graph.

Everything below is self-contained (only `Mathlib` is imported).
-/


open MagnitudeTope

open scoped Classical

/-! ## 1. Chambers of the coordinate arrangement in `ℝⁿ` -/


variable {n : ℕ}









/-! ## 2. The tope graph and its distance function -/


variable {n : ℕ}










/-! ## 3. Magnitude chains and magnitude homology in degree 1 -/


variable {V : Type*} {G : SimpleGraph V}















/-- A surjection onto a projective module splits. -/
private theorem split_of_surjective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : LinearMap.range f = ⊤) :
    Nonempty ((LinearMap.ker f × N) ≃ₗ[R] M) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f hf
  have hfg : ∀ x, f (g x) = x := fun x => congrArg (fun (h : N →ₗ[R] N) => h x) hg
  refine ⟨LinearEquiv.ofLinear ((LinearMap.ker f).subtype.coprod g)
    (LinearMap.prod (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - g.comp f) (by
      intro m
      simp [LinearMap.mem_ker, hfg])) f) ?_ ?_⟩
  · ext m
    simp
  · ext x <;> simp [hfg]



/-! ## 4. Diagonal cycles in bidegree `(2,2)` -/


variable {V : Type*} {G : SimpleGraph V}








/-! ## 5. Application: magnitude homology of the tope graph -/


variable {n : ℕ}












/-! ## 6. The Coxeter group `(ℤ/2)ⁿ` and its Cayley graph -/





variable {n : ℕ}


















open MagnitudeTope in
theorem solution(hG : G.Connected) {ℓ : ℕ} (h : 2 ≤ ℓ) :
    Nonempty ((LinearMap.ker (delta2 hG ℓ) × (Gen1 G ℓ →₀ ℤ)) ≃ₗ[ℤ] (Gen2 G ℓ →₀ ℤ)) :=
  split_of_surjective _ (delta2_range_eq_top hG h)
