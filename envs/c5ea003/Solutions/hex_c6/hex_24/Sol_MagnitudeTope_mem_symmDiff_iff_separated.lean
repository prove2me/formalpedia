-- Prove2me | solution 1 for MagnitudeTope.mem_symmDiff_iff_separated
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:34:40.999924+00:00
-- url     : https://prove2.me/submissions/c3d84dd2-b40e-4ef2-a98c-3390fdd2d31e

-- Sol generated from Geometry/MagnitudeTopeGraphs.lean
import Mathlib
import Definitions.hex_9c.hex_b5.Def_Geometry_MagnitudeTopeGraphs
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


















/-! ## 4. Diagonal cycles in bidegree `(2,2)` -/


variable {V : Type*} {G : SimpleGraph V}








/-! ## 5. Application: magnitude homology of the tope graph -/


variable {n : ℕ}












/-! ## 6. The Coxeter group `(ℤ/2)ⁿ` and its Cayley graph -/





variable {n : ℕ}


















open MagnitudeTope in
theorem solution{s t : Finset (Fin n)} {x y : Fin n → ℝ}
    (hx : x ∈ chamber s) (hy : y ∈ chamber t) (i : Fin n) :
    i ∈ symmDiff s t ↔ x i * y i < 0 := by
  rw [Finset.mem_symmDiff]
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t
  · have h1 := hx.1 i his
    have h2 := hy.1 i hit
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact absurd hit h
      · exact absurd his h
    · intro h; exact absurd h (by nlinarith)
  · have h1 := hx.1 i his
    have h2 := hy.2 i hit
    exact ⟨fun _ => by nlinarith, fun _ => Or.inl ⟨his, hit⟩⟩
  · have h1 := hx.2 i his
    have h2 := hy.1 i hit
    exact ⟨fun _ => by nlinarith, fun _ => Or.inr ⟨hit, his⟩⟩
  · have h1 := hx.2 i his
    have h2 := hy.2 i hit
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h his
      · exact absurd h hit
    · intro h; exact absurd h (by nlinarith)
