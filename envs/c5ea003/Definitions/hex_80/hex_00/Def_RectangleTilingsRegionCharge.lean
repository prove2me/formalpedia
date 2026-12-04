-- Prove2me | Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
-- name    : RectangleTilingsRegionCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:49.239631+00:00
-- url     : https://prove2.me/theorems/80001243-d0b5-55e5-aa2f-5d837bfd4137
-- title:
--   RectangleTilingsRegionCharge

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

noncomputable section

/-- The Laurent monomial for the lattice point u. -/
def latticeMonomial {d : ℕ} (u : Site d) : LaurentRing d :=
  AddMonoidAlgebra.of ℤ (Site d) (Multiplicative.ofAdd u)

@[simp] theorem latticeMonomial_add {d : ℕ} (u v : Site d) :
    latticeMonomial (u + v) = latticeMonomial u * latticeMonomial v :=
  (AddMonoidAlgebra.of ℤ (Site d)).map_mul (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

private theorem offsetVector_eq_sum {d : ℕ} {R : Box d} (o : Offset R) :
    offsetVector o = ∑ i : Fin d, Pi.single i ((o i).val : ℤ) := by
  funext j
  simp [offsetVector, Finset.sum_apply, Pi.single_apply]

private theorem coordinateMonomial_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    (coordinateMonomial i : LaurentRing d) ^ n = latticeMonomial (Pi.single i (n : ℤ)) := by
  change latticeMonomial (Pi.single i (1 : ℤ)) ^ n = _
  unfold latticeMonomial
  rw [← map_pow, ← ofAdd_nsmul]
  have h : n • (Pi.single i (1 : ℤ) : Site d) = Pi.single i (n : ℤ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  rw [h]

theorem rectangleLaurentPolynomial_eq_sum_offsets {d : ℕ} (R : Box d) :
    rectangleLaurentPolynomial (fun i => (R i : ℕ)) =
      ∑ o : Offset R, latticeMonomial (offsetVector o) := by
  unfold rectangleLaurentPolynomial geometricFactor
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp_rw [coordinateMonomial_pow]
  rw [offsetVector_eq_sum]
  unfold latticeMonomial
  rw [ofAdd_sum, map_prod]

/-- The finite set of cells in a single translated box. -/
def AnchoredBox.finsetCells {d : ℕ} {P : Finset (Box d)} (T : AnchoredBox P) :
    Finset (Site d) :=
  Finset.univ.map {
    toFun := fun o : Offset T.tile.val => T.anchor + offsetVector o
    inj' := by
      intro a b hab
      have h := add_left_cancel hab
      funext i
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun h i) }

theorem AnchoredBox.mem_finsetCells_iff {d : ℕ} {P : Finset (Box d)}
    (T : AnchoredBox P) (u : Site d) : u ∈ T.finsetCells ↔ u ∈ T.cells := by
  simp [AnchoredBox.finsetCells, AnchoredBox.cells]

/-- The charge of a finite lattice region is the sum of its monomials in the tile quotient. -/
def finiteRegionCharge {d : ℕ} (P : Finset (Box d)) (region : Finset (Site d)) :
    RectangleChargeRing P :=
  ∑ u ∈ region, Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)

theorem finiteRegionCharge_union {d : ℕ} (P : Finset (Box d))
    (A B : Finset (Site d)) (h : Disjoint A B) :
    finiteRegionCharge P (A ∪ B) = finiteRegionCharge P A + finiteRegionCharge P B :=
  Finset.sum_union h

/-- Every translate of a palette tile has zero charge. -/
theorem AnchoredBox.finiteRegionCharge_eq_zero {d : ℕ} {P : Finset (Box d)}
    (T : AnchoredBox P) : finiteRegionCharge P T.finsetCells = 0 := by
  unfold finiteRegionCharge AnchoredBox.finsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, latticeMonomial_add, map_mul]
  rw [← Finset.mul_sum, ← map_sum, ← rectangleLaurentPolynomial_eq_sum_offsets]
  change _ * rectangleCharge P (fun i => (T.tile.val i : ℕ)) = 0
  rw [rectangleCharge_eq_zero_of_mem T.tile.property, mul_zero]

/-- Every finite disjoint union of translated palette tiles has zero charge. -/
theorem finiteRegionCharge_tile_union {d : ℕ} {P : Finset (Box d)}
    (T : Finset (AnchoredBox P))
    (hT : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells) :
    finiteRegionCharge P (T.biUnion AnchoredBox.finsetCells) = 0 := by
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hT]
  exact Finset.sum_eq_zero fun B _ => B.finiteRegionCharge_eq_zero





end

end ContinuousRectangleTilings


