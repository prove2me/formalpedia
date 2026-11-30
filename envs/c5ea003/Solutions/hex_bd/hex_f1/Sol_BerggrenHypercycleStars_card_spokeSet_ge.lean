-- Prove2me | solution 1 for BerggrenHypercycleStars.card_spokeSet_ge
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T03:34:29.137371+00:00
-- url     : https://prove2.me/submissions/837a50ff-f49f-4afd-9e11-ad6e0b0c9c92

-- Sol generated from Cryptography/BerggrenStars/HypercycleStars.lean
import Mathlib
import Definitions.hex_d5.hex_db.Def_Cryptography_BerggrenStars_HypercycleStars
import Theorems.hex_03.hex_49.Thm_BerggrenHypercycleStars_spoke_realized_iff

/-!
# The stars of the Berggren tree: hypercycle pencils in the Poincaré half-plane

This file explains, and proves exactly, the *visual* structure of the Berggren tree of
primitive Pythagorean triples embedded in the Poincaré upper half-plane `ℍ` by the Euclid
seed map

  `z(m, n) = (n + i) / m`,

namely the **families of straight lines that emanate from rational boundary points** and
which dominate any picture of the embedded tree.

## The phenomenon

Fix a boundary point `p/q ∈ ℚ ⊆ ∂ℍ` and an integer `k`. The seeds `(m, n)` with
`q * n - p * m = k` satisfy `Re z = p/q + (k/q) * Im z`, so they all lie on one Euclidean
half-line emanating from `p/q`. Such a Euclidean ray is *not* a geodesic: it is a
**hypercycle**, the curve of points at constant hyperbolic distance from the vertical
geodesic `(p/q, ∞)`. The main theorem `distVLine_hpoint` computes that distance exactly:

  `d_ℍ(z(m,n), geodesic at p/q) = arsinh (|q n - p m| / q)`.

So the picture is a superposition of *stars*: over each rational boundary point `p/q` sits
a discrete pencil of hypercycles indexed by `k ∈ ℤ`, at the quantized distances
`arsinh (|k| / q)`.

## Main results

* `isLeast_dist_vline`, `distVLine_eq` : for any `z ∈ ℍ` and any `a ∈ ℝ`, the distance from
  `z` to the complete geodesic `{Re = a}` is attained and equals `arsinh (|Re z - a| / Im z)`
  (a general half-plane fact, proved from `UpperHalfPlane.cosh_dist'`).
* `distVLine_hpoint` : the star formula above; `spoke_dist`, `costar_dist` : its two
  arithmetically meaningful specialisations, `arsinh n` at the boundary point `0` and
  `arsinh (m - n)` at the boundary point `1`.
* `charge_e1_eq`, `charge_e2_eq` : the two conserved *Lorentzian charges* of the Berggren
  action, `⟨v, e₁⟩ = -2n²` and `⟨v, e₂⟩ = -(m-n)²`, are exactly `-2 sinh²` and `-sinh²` of
  these two hyperbolic distances. The arithmetic invariants *are* geometric ones.
* `seedR_preserves_spoke`, `seedL_preserves_costar` : the Berggren move `B₃` slides a node
  along its `0`-hypercycle and `B₁` slides it along its `1`-hypercycle — each generator
  preserves one star exactly.
* `seedM_pell_flip`, `seedM_sinh_relation` : the third move `B₂` preserves no line of either
  star but negates the Pell form `m² - 2mn - n² = sinh²d₁ - 2 sinh²d₀`; this is the exact
  hyperbolic meaning of the Pell boundary layer.
* `spoke_tendsto_zero`, `costar_tendsto_one` : iterating `B₃` (resp. `B₁`) drives the node to
  the boundary point `0` (resp. `1`) *along* its hypercycle — the rays really do radiate out
  of the edge of the half-plane.
* `spoke_realized_iff` : an **exact census of the star**. The spoke index `n` occurs inside
  the hyperbolic ball `B(i, R)` if and only if `(n² + n + 1)/(n + 1) ≤ cosh R`; consequently
  the set of realized spoke indices is the initial interval `[1, K]` with
  `cosh R - 1 ≤ K < cosh R` (`spoke_realized_of_le`, `lt_cosh_of_spoke_realized`), so the
  number of visible rays in a ball of radius `R` is `Θ(e^R)`.
* `factoring_star_search_cost` : the cryptographic consequence. For odd `N` with two
  primitive representations, the nodes carrying `N` live in a ball of radius
  `R = ½ log N + log 2`, and the number of distinct hypercycles of the `0`-star meeting that
  ball is at least `√N / 2 - 1`: organising the collision search by star index costs `Θ(√N)`,
  the same as the naive enumeration.
* `dist_ge_spoke_gap` : colliding nodes, though at almost equal radius, are separated by at
  least the difference of their `arsinh` spoke indices, which is typically `≍ ½ log N`.

All of this is proved for Mathlib's genuine hyperbolic metric on `UpperHalfPlane`.
-/

open BerggrenHypercycleStars

open Real UpperHalfPlane

noncomputable section

/-! ## Part 0. Euclid seeds and the half-plane embedding

These mirror the definitions used elsewhere in the catalog for the Berggren tree. -/








/-! ## Part 1. The exact distance from a point to a vertical geodesic

The complete geodesics of `ℍ` with one endpoint at `∞` are the vertical lines `{Re = a}`.
We compute the distance from an arbitrary point to such a line, exactly, and show the
infimum is attained (at the *foot* of the perpendicular). -/
















/-! ## Part 2. The star over a rational boundary point

For a boundary point `p/q` and a seed `(m,n)`, the distance from `z(m,n)` to the geodesic
`(p/q, ∞)` depends only on the integer linear form `q n - p m`. -/




/-! ## Part 3. The Lorentzian charges are hyperbolic distances

The Berggren action preserves the Lorentz form `⟨v,w⟩ = v₁w₁ + v₂w₂ - v₃w₃` on the light cone
of Pythagorean triples, and the pairings with the two isotropic vectors `e₁ = (1,0,1)`,
`e₂ = (0,1,1)` are the standard conserved "charges". We identify them with the two stars. -/







/-! ## Part 4. Each Berggren generator slides along one star -/






/-! ## Part 5. The rays really do radiate out of the boundary -/


/-! ## Part 6. Exact census of the star, and the cost of a star-organised search -/




/-- Every spoke index up to `cosh R - 1` is realized in the ball of radius `R`. -/
theorem spoke_realized_of_le (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
    (h : (n : ℝ) + 1 ≤ Real.cosh R) :
    ∃ m : ℕ, ∃ hm : 0 < m, IsSeed m n ∧ dist (hpoint m n hm) UpperHalfPlane.I ≤ R := by
  rw [spoke_realized_iff n hn R hR]
  refine le_trans ?_ h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(by exact_mod_cast hn : (1:ℝ) ≤ n)]

/-- Conversely, a realized spoke index is strictly below `cosh R`: the star is visible out to
radius `arsinh` of about `e^R`, and no further. -/
theorem lt_cosh_of_spoke_realized (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
    (h : ∃ m : ℕ, ∃ hm : 0 < m, IsSeed m n ∧ dist (hpoint m n hm) UpperHalfPlane.I ≤ R) :
    (n : ℝ) < Real.cosh R := by
  rw [spoke_realized_iff n hn R hR] at h
  refine lt_of_lt_of_le ?_ h
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [(by exact_mod_cast hn : (1:ℝ) ≤ n)]


/-- Membership in `spokeSet` is exactly the realizability condition: the ambient bound
`⌊cosh R⌋₊` discards nothing, by `lt_cosh_of_spoke_realized`. -/
theorem mem_spokeSet_iff (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    n ∈ spokeSet R ↔ 0 < n ∧
      ∃ m : ℕ, ∃ hm : 0 < m, IsSeed m n ∧ dist (hpoint m n hm) UpperHalfPlane.I ≤ R := by
  classical
  rw [spokeSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    exact Nat.le_floor (le_of_lt (lt_cosh_of_spoke_realized n h1 R hR h2))






/-! ## Part 7. The hyperbolic distance between colliding nodes *is* Euler's factoring datum

Euler's method factors `N` from two essentially different representations
`N = m₁² + n₁² = m₂² + n₂²` through the integer `G = m₁m₂ + n₁n₂`, whose gcd with `N` is a
proper divisor. We show that `G` is determined by the *hyperbolic distance* between the two
corresponding nodes: the arithmetic of the factorization is visible in the picture. -/






/-! ## Part 8. Motion along a ray: the steps shrink but the ray is infinitely long

Iterating `B₃` slides a node along one hypercycle of the `0`-star. The hyperbolic step length
of that motion is given by an exact formula and tends to `0`: the nodes crowd together as the
ray approaches the boundary point `0`. Nevertheless the ray has infinite hyperbolic length. -/






/-! ## Part 9. Separation: how close two nodes of the picture can be -/




/-! ## Part 10. Diophantine avoidance and the bookkeeping of the two star indices -/







open BerggrenHypercycleStars in
theorem solution(R : ℝ) (hR : 0 ≤ R) :
    Real.cosh R - 2 ≤ (spokeSet R).card := by
  classical
  have hc1 : (1 : ℝ) ≤ Real.cosh R := Real.one_le_cosh R
  set K : ℕ := ⌊Real.cosh R - 1⌋₊ with hK
  have hsub : Finset.Icc 1 K ⊆ spokeSet R := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 0 < n := hn.1
    have hnK : (n : ℝ) ≤ Real.cosh R - 1 :=
      le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
    have hreal : ∃ m : ℕ, ∃ hm : 0 < m, IsSeed m n ∧ dist (hpoint m n hm) UpperHalfPlane.I ≤ R :=
      spoke_realized_of_le n hn1 R hR (by linarith)
    rw [mem_spokeSet_iff R hR]
    exact ⟨hn1, hreal⟩
  have hcard : K ≤ (spokeSet R).card := by
    have := Finset.card_le_card hsub
    simpa using this
  have hKR : Real.cosh R - 1 - 1 ≤ (K : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.cosh R - 1)
    linarith
  have : ((K : ℝ)) ≤ (spokeSet R).card := by exact_mod_cast hcard
  linarith
