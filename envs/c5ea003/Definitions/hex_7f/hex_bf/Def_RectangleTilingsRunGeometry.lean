-- Prove2me | Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
-- name    : RectangleTilingsRunGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:26:31.064485+00:00
-- url     : https://prove2.me/theorems/7fbf5617-b421-5e7b-bf92-2763fa9af54c
-- title:
--   RectangleTilingsRunGeometry

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Geometric core and run decomposition

Each axis is cut at a bounded residue-core endpoint. The resulting 2^d
half-open boxes form an actual disjoint partition, including empty pieces.
In dimension four all pieces with two M-divisible tail axes have zero
charge under P. The surviving pieces are the bounded core and literal
single-axis rods, at their exact translated positions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A bounded core with a zero or sufficiently long M-divisible tail.
Short intervals are retained whole in the bounded core catalogue. -/
theorem exists_bounded_run_split (M base h0 N : ℕ) (hM : 0 < M)
    (hbase : h0 ≤ base) (hN : h0 ≤ N) :
    ∃ r q : ℕ, N = r + M * q ∧ h0 ≤ r ∧ r < base + M + h0 ∧
      (q = 0 ∨ h0 ≤ M * q) := by
  by_cases hshort : N < base + M + h0
  · exact ⟨N, 0, by simp, hN, hshort, Or.inl rfl⟩
  · have hbaseN : base ≤ N := by omega
    let r := base + (N - base) % M
    let q := (N - base) / M
    have hr : base ≤ r ∧ r < base + M := by
      have hmod := Nat.mod_lt (N - base) hM
      dsimp [r]
      omega
    have hdecomp : N = r + M * q := by
      have he := Nat.mod_add_div (N - base) M
      dsimp [r, q]
      omega
    exact ⟨r, q, hdecomp, hbase.trans hr.1, by omega, Or.inr (by omega)⟩

theorem run_core_dvd_of_dvd {n N r M q : ℕ} (heq : N = r + M * q)
    (hnN : n ∣ N) (hnM : n ∣ M) : n ∣ r := by
  have htail : n ∣ M * q := hnM.trans (dvd_mul_right M q)
  have hsub := Nat.dvd_sub hnN htail
  have he : N - M * q = r := by omega
  simpa only [he] using hsub

def runGeometryBox {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨anchor, fun i => anchor i + (side i : ℤ)⟩

def runGeometryCells {d : ℕ} (B : HalfOpenLatticeBox d) : Finset (Site d) :=
  Fintype.piFinset (fun i => Finset.Ico (B.lower i) (B.upper i))

@[simp] theorem mem_runGeometryCells {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d) :
    u ∈ runGeometryCells B ↔ u ∈ B.cells := by
  simp [runGeometryCells, Fintype.mem_piFinset, HalfOpenLatticeBox.cells]

def runPieceAnchor {d : ℕ} (anchor : Site d) (r : Fin d → ℕ) (e : MacroVariant d) : Site d :=
  fun i => if e i then anchor i + (r i : ℤ) else anchor i

def runPieceSides {d : ℕ} (r tail : Fin d → ℕ) (e : MacroVariant d) : Fin d → ℕ :=
  fun i => if e i then tail i else r i

def runGeometryPiece {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (e : MacroVariant d) :
    HalfOpenLatticeBox d := runGeometryBox (runPieceAnchor anchor r e) (runPieceSides r tail e)

theorem runGeometryPiece_subset {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    (e : MacroVariant d) :
    (runGeometryPiece anchor r tail e).cells ⊆
      (runGeometryBox anchor (fun i => r i + tail i)).cells := by
  intro u hu i
  have hi := hu i
  cases he : e i <;>
    simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, he, Nat.cast_add] at hi ⊢ <;>
    omega













abbrev RunOffset {d : ℕ} (side : Fin d → ℕ) := (i : Fin d) → Fin (side i)

def runOffsetVector {d : ℕ} {side : Fin d → ℕ} (o : RunOffset side) : Site d :=
  fun i => ((o i).val : ℤ)

def runOffsetCells {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) : Finset (Site d) :=
  Finset.univ.map {
    toFun := fun o : RunOffset side => anchor + runOffsetVector o
    inj' := by
      intro a b hab
      have h := add_left_cancel hab
      funext i
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun h i) }

theorem runGeometryCells_eq_offsetCells {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) :
    runGeometryCells (runGeometryBox anchor side) = runOffsetCells anchor side := by
  classical
  ext u
  simp only [mem_runGeometryCells, runOffsetCells, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hu
    let o : RunOffset side := fun i => ⟨(u i - anchor i).toNat, by
      have hi := hu i
      change anchor i ≤ u i ∧ u i < anchor i + (side i : ℤ) at hi
      exact (Int.toNat_lt (by omega : 0 ≤ u i - anchor i)).mpr (by omega)⟩
    refine ⟨o, ?_⟩
    funext i
    have hi := (hu i).1
    change anchor i ≤ u i at hi
    change anchor i + (((u i - anchor i).toNat : ℕ) : ℤ) = u i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · rintro ⟨o, rfl⟩
    intro i
    have hpos : 0 ≤ ((o i).val : ℤ) := Nat.cast_nonneg _
    have hlt : ((o i).val : ℤ) < (side i : ℤ) := by exact_mod_cast (o i).isLt
    change anchor i ≤ anchor i + ((o i).val : ℤ) ∧
      anchor i + ((o i).val : ℤ) < anchor i + (side i : ℤ)
    constructor <;> omega

private theorem run_offsetVector_eq_sum {d : ℕ} {side : Fin d → ℕ} (o : RunOffset side) :
    runOffsetVector o = ∑ i : Fin d, Pi.single i ((o i).val : ℤ) := by
  funext j
  simp [runOffsetVector, Finset.sum_apply, Pi.single_apply]

private theorem run_coordinateMonomial_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    (coordinateMonomial i : LaurentRing d) ^ n = latticeMonomial (Pi.single i (n : ℤ)) := by
  change latticeMonomial (Pi.single i (1 : ℤ)) ^ n = _
  unfold latticeMonomial
  rw [← map_pow, ← ofAdd_nsmul]
  have h : n • (Pi.single i (1 : ℤ) : Site d) = Pi.single i (n : ℤ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  rw [h]

theorem rectangleLaurentPolynomial_eq_sum_runOffsets {d : ℕ} (side : Fin d → ℕ) :
    rectangleLaurentPolynomial side = ∑ o : RunOffset side, latticeMonomial (runOffsetVector o) := by
  unfold rectangleLaurentPolynomial geometricFactor
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp_rw [run_coordinateMonomial_pow]
  rw [run_offsetVector_eq_sum]
  unfold latticeMonomial
  rw [ofAdd_sum, map_prod]

/-- Literal finite-region charge of an arbitrary translated half-open
integer box, allowing zero side lengths. -/
theorem finiteRegionCharge_runGeometryBox {d : ℕ} (palette : Finset (Box d))
    (anchor : Site d) (side : Fin d → ℕ) :
    finiteRegionCharge palette (runGeometryCells (runGeometryBox anchor side)) =
      Ideal.Quotient.mk (rectangleChargeIdeal palette) (latticeMonomial anchor) *
        rectangleCharge palette side := by
  rw [runGeometryCells_eq_offsetCells]
  unfold finiteRegionCharge runOffsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, latticeMonomial_add, map_mul]
  rw [← Finset.mul_sum, ← map_sum, ← rectangleLaurentPolynomial_eq_sum_runOffsets]
  rfl





def runSingleVariant {d : ℕ} (i : Fin d) : MacroVariant d := fun j => decide (j = i)

def runGeometryRod {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (i : Fin d) :
    HalfOpenLatticeBox d :=
  runGeometryBox (anchor + Pi.single i (r i : ℤ)) (Function.update r i (tail i))



theorem runGeometryPiece_single {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (i : Fin d) :
    runGeometryPiece anchor r tail (runSingleVariant i) = runGeometryRod anchor r tail i := by
  have ha : runPieceAnchor anchor r (runSingleVariant i) = anchor + Pi.single i (r i : ℤ) := by
    funext j
    by_cases hji : j = i
    · subst j; simp [runPieceAnchor, runSingleVariant]
    · simp [runPieceAnchor, runSingleVariant, hji]
  have hs : runPieceSides r tail (runSingleVariant i) = Function.update r i (tail i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp [runPieceSides, runSingleVariant]
    · simp [runPieceSides, runSingleVariant, hji]
  unfold runGeometryPiece runGeometryRod
  rw [ha, hs]







def runSideLengths {d : ℕ} (B : HalfOpenLatticeBox d) : Fin d → ℕ :=
  fun i => (B.upper i - B.lower i).toNat

theorem runGeometryBox_sideLengths {d : ℕ} (B : HalfOpenLatticeBox d)
    (hvalid : ∀ i, B.lower i ≤ B.upper i) :
    B = runGeometryBox B.lower (runSideLengths B) := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change B.upper i = B.lower i + ((B.upper i - B.lower i).toNat : ℤ)
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hvalid i))]
    omega





end ContinuousRectangleTilings


