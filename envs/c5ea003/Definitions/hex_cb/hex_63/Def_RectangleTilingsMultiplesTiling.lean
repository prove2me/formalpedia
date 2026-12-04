-- Prove2me | Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
-- name    : RectangleTilingsMultiplesTiling
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:16:35.909035+00:00
-- url     : https://prove2.me/theorems/cb63e6fc-838c-52e0-b182-707473f75192
-- title:
--   RectangleTilingsMultiplesTiling

import Mathlib.Data.Int.Interval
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Finite tilings of coordinatewise multiples of one box

Restrict the exact periodic quotient-and-offset partition to the indices
of a finite rectangle. The resulting copies are original palette tiles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def HalfOpenLatticeBox.finsetCells {d : ℕ} (B : HalfOpenLatticeBox d) : Finset (Site d) :=
  Fintype.piFinset (fun i => Finset.Ico (B.lower i) (B.upper i))

theorem HalfOpenLatticeBox.mem_finsetCells_iff {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d) :
    u ∈ B.finsetCells ↔ u ∈ B.cells := by
  simp [HalfOpenLatticeBox.finsetCells, HalfOpenLatticeBox.cells, Fintype.mem_piFinset]

def multiplesBox {d : ℕ} (a : Site d) (R : Box d) (copies : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨a, fun i => a i + (copies i : ℤ) * (R i : ℤ)⟩

private def gridZeroPhase {d : ℕ} (R : Box d) : Offset R :=
  fun i => ⟨0, (R i).property⟩

private abbrev MultipleGridIndex {d : ℕ} (copies : Fin d → ℕ) := (i : Fin d) → Fin (copies i)

private def gridIndexVector {d : ℕ} {copies : Fin d → ℕ} (k : MultipleGridIndex copies) : Site d :=
  fun i => ((k i).val : ℤ)

private def multipleGridTile {d : ℕ} {P : Finset (Box d)} (a : Site d)
    (R : ↥P) {copies : Fin d → ℕ} (k : MultipleGridIndex copies) : AnchoredBox P :=
  ⟨R, a + periodicGridAnchor R.val (gridZeroPhase R.val) (gridIndexVector k)⟩

/-- The palette copies with quotient indices inside the specified box. -/
def multipleGridTiles {d : ℕ} {P : Finset (Box d)} (a : Site d) (R : ↥P)
    (copies : Fin d → ℕ) : Finset (AnchoredBox P) := by
  classical
  exact (Finset.univ : Finset (MultipleGridIndex copies)).image (multipleGridTile a R)

private theorem mem_multipleGridTile_iff {d : ℕ} {P : Finset (Box d)} (a : Site d)
    (R : ↥P) {copies : Fin d → ℕ} (k : MultipleGridIndex copies) (u : Site d) :
    u ∈ (multipleGridTile a R k).finsetCells ↔ ∃ o : Offset R.val,
      u - a = periodicGridAnchor R.val (gridZeroPhase R.val) (gridIndexVector k) + offsetVector o := by
  rw [AnchoredBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨o, ?_⟩
    rw [← ho]
    change a + _ + _ - a = _
    abel
  · rintro ⟨o, ho⟩
    refine ⟨o, ?_⟩
    change a + periodicGridAnchor R.val (gridZeroPhase R.val) (gridIndexVector k) +
      offsetVector o = u
    calc
      _ = a + (u - a) := by rw [ho, add_assoc]
      _ = u := by abel

theorem multipleGridTiles_pairwiseDisjoint {d : ℕ} {P : Finset (Box d)} (a : Site d)
    (R : ↥P) (copies : Fin d → ℕ) :
    (multipleGridTiles a R copies : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells := by
  classical
  intro B hB C hC hne
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨o, ho⟩ := (mem_multipleGridTile_iff a R k u).mp hu
  obtain ⟨v, hv⟩ := (mem_multipleGridTile_iff a R l u).mp hv
  have he : (gridIndexVector k, o) = (gridIndexVector l, v) :=
    (periodicGrid_partition R.val (gridZeroPhase R.val) (u - a)).unique ho hv
  have hk := congrArg Prod.fst he
  have hkl : k = l := by
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun hk i))
  exact hne (congrArg (multipleGridTile a R) hkl)

theorem multipleGridTiles_union {d : ℕ} {P : Finset (Box d)} (a : Site d) (R : ↥P)
    (copies : Fin d → ℕ) :
    (multipleGridTiles a R copies).biUnion AnchoredBox.finsetCells =
      (multiplesBox a R.val copies).finsetCells := by
  classical
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    obtain ⟨B, hB, huB⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨o, ho⟩ := (mem_multipleGridTile_iff a R k u).mp huB
    intro i
    have hRi : 0 < (R.val i : ℤ) := by exact_mod_cast (R.val i).property
    have hki : ((k i).val : ℤ) < (copies i : ℤ) := by exact_mod_cast (k i).isLt
    have hoi : 0 ≤ offsetVector o i ∧ offsetVector o i < (R.val i : ℤ) := by
      constructor
      · exact Int.natCast_nonneg _
      · change ((o i).val : ℤ) < (R.val i : ℤ)
        exact_mod_cast (o i).isLt
    have hcoord := congrFun ho i
    change u i - a i = 0 + ((k i).val : ℤ) * (R.val i : ℤ) + offsetVector o i at hcoord
    have hlo : 0 ≤ ((k i).val : ℤ) * (R.val i : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) hRi.le
    have hhi : ((k i).val : ℤ) * (R.val i : ℤ) + offsetVector o i <
        (copies i : ℤ) * (R.val i : ℤ) := by
      calc
        _ < ((k i).val : ℤ) * (R.val i : ℤ) + (R.val i : ℤ) := by omega
        _ = (((k i).val : ℤ) + 1) * (R.val i : ℤ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hRi.le
    change a i ≤ u i ∧ u i < a i + (copies i : ℤ) * (R.val i : ℤ)
    omega
  · intro hu
    obtain ⟨⟨k, o⟩, ho, _⟩ := periodicGrid_partition R.val (gridZeroPhase R.val) (u - a)
    have hk (i : Fin d) : 0 ≤ k i ∧ k i < (copies i : ℤ) := by
      have hRi : 0 < (R.val i : ℤ) := by exact_mod_cast (R.val i).property
      have hoi : 0 ≤ offsetVector o i ∧ offsetVector o i < (R.val i : ℤ) := by
        constructor
        · exact Int.natCast_nonneg _
        · change ((o i).val : ℤ) < (R.val i : ℤ)
          exact_mod_cast (o i).isLt
      have hcoord := congrFun ho i
      change u i - a i = 0 + k i * (R.val i : ℤ) + offsetVector o i at hcoord
      have hui := hu i
      change a i ≤ u i ∧ u i < a i + (copies i : ℤ) * (R.val i : ℤ) at hui
      constructor
      · by_contra hneg
        have hle := mul_le_mul_of_nonneg_right (show k i ≤ -1 by omega) hRi.le
        rw [neg_one_mul] at hle
        omega
      · by_contra hge
        have hle := mul_le_mul_of_nonneg_right (show (copies i : ℤ) ≤ k i by omega) hRi.le
        omega
    let index : MultipleGridIndex copies := fun i => ⟨(k i).toNat, by
      have hcast : ((k i).toNat : ℤ) < (copies i : ℤ) := by
        rw [Int.toNat_of_nonneg (hk i).1]
        exact (hk i).2
      exact_mod_cast hcast⟩
    have hindex : gridIndexVector index = k := funext fun i => Int.toNat_of_nonneg (hk i).1
    refine Finset.mem_biUnion.mpr ⟨multipleGridTile a R index,
      Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (mem_multipleGridTile_iff a R index u).mpr ⟨o, by simpa only [hindex] using ho⟩

/-- An ordered finite box with side lengths divisible by those of `R` has a
positive finite tiling, using only translated copies of `R`. -/
theorem exists_multipleGridTiling {d : ℕ} {P : Finset (Box d)} (B : HalfOpenLatticeBox d)
    (R : ↥P) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = B.finsetCells := by
  classical
  choose k hk using hdvd
  have hnonneg (i : Fin d) : 0 ≤ k i := by
    have hRi : 0 < (R.val i : ℤ) := by exact_mod_cast (R.val i).property
    apply nonneg_of_mul_nonneg_left _ hRi
    rw [mul_comm, ← hk i]
    exact sub_nonneg.mpr (hordered i)
  let copies (i : Fin d) := (k i).toNat
  have hB : multiplesBox B.lower R.val copies = B := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext i
      change B.lower i + ((k i).toNat : ℤ) * (R.val i : ℤ) = B.upper i
      rw [Int.toNat_of_nonneg (hnonneg i), mul_comm, ← hk i]
      omega
  refine ⟨multipleGridTiles B.lower R copies, ?_, multipleGridTiles_pairwiseDisjoint _ _ _, ?_⟩
  · intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    rfl
  · rw [multipleGridTiles_union, hB]



end ContinuousRectangleTilings


