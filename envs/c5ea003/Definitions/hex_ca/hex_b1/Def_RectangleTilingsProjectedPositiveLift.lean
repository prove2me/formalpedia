-- Prove2me | Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
-- name    : RectangleTilingsProjectedPositiveLift
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:49:09.098479+00:00
-- url     : https://prove2.me/theorems/cab1a00d-68ee-56b2-92e9-406908f887e7
-- title:
--   RectangleTilingsProjectedPositiveLift

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Positive tiling and packet lifting through a literal interval

An original preimage is selected once per projected tile type. Extruded
carriers tile by copies of that same original, and extrusion preserves
disjointness and all finite covers exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_originalOfProjected (P : Finset (Box 4)) (i : Fin 4)
    (R : ↥(deleteAxisPalette P i)) : ∃ S : ↥P, deleteAxisBox i S.val = R.val := by
  obtain ⟨S, hS, hproj⟩ := Finset.mem_image.mp R.property
  exact ⟨⟨S, hS⟩, hproj⟩

/-- The original preimage depends only on the projected type. -/
def originalOfProjected (P : Finset (Box 4)) (i : Fin 4) (R : ↥(deleteAxisPalette P i)) : ↥P :=
  (exists_originalOfProjected P i R).choose

theorem originalOfProjected_projection (P : Finset (Box 4)) (i : Fin 4)
    (R : ↥(deleteAxisPalette P i)) : deleteAxisBox i (originalOfProjected P i R).val = R.val :=
  (exists_originalOfProjected P i R).choose_spec

def extrudedBox (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 4 :=
  ⟨Fin.insertNth (α := fun _ : Fin 4 => ℤ) i a B.lower,
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + (L : ℤ)) B.upper⟩

@[simp] theorem extrudedBox_normal_lower (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    (extrudedBox i a L B).lower i = a := by simp [extrudedBox]

@[simp] theorem extrudedBox_normal_upper (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    (extrudedBox i a L B).upper i = a + (L : ℤ) := by simp [extrudedBox]

@[simp] theorem extrudedBox_transverse_lower (i : Fin 4) (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox 3) (j : Fin 3) :
    (extrudedBox i a L B).lower (i.succAbove j) = B.lower j := by simp [extrudedBox]

@[simp] theorem extrudedBox_transverse_upper (i : Fin 4) (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox 3) (j : Fin 3) :
    (extrudedBox i a L B).upper (i.succAbove j) = B.upper j := by simp [extrudedBox]

theorem mem_extrudedRegion (i : Fin 4) (a : ℤ) (L : ℕ) (F : Finset (Site 3)) (u : Site 4) :
    u ∈ extrudedRegion i a L F ↔ a ≤ u i ∧ u i < a + (L : ℤ) ∧ Fin.removeNth i u ∈ F := by
  classical
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hbase : p.2 ∈ F := (Finset.mem_product.mp hp).2
    have ht0 : (0 : ℤ) ≤ p.1.val := Int.natCast_nonneg _
    have htL : (p.1.val : ℤ) < L := by exact_mod_cast p.1.isLt
    simpa only [extrusionPoint, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
      (And.intro (show a ≤ a + (p.1.val : ℤ) by omega)
        (And.intro (show a + (p.1.val : ℤ) < a + (L : ℤ) by omega) hbase))
  · rintro ⟨hlo, hhi, hu⟩
    let t : Fin L := ⟨(u i - a).toNat, by
      have hcast : (((u i - a).toNat : ℕ) : ℤ) < L := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      exact_mod_cast hcast⟩
    have heq : extrusionPoint i a (t, Fin.removeNth i u) = u := by
      change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (a + ((u i - a).toNat : ℤ))
        (Fin.removeNth i u) = u
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, Fin.insertNth_self_removeNth]
    exact Finset.mem_image.mpr ⟨(t, Fin.removeNth i u),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, heq⟩

/-- Literal extrusion of a rectangle is exactly its inserted-coordinate box. -/
theorem extrudedRegion_box (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3) :
    extrudedRegion i a L B.finsetCells = (extrudedBox i a L B).finsetCells := by
  ext u
  rw [mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨hlo, hhi, hB⟩
    change ∀ k, (extrudedBox i a L B).lower k ≤ u k ∧ u k < (extrudedBox i a L B).upper k
    apply (Fin.forall_iff_succAbove (P := fun k =>
      (extrudedBox i a L B).lower k ≤ u k ∧ u k < (extrudedBox i a L B).upper k) i).mpr
    refine ⟨by simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper] using And.intro hlo hhi, ?_⟩
    intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB j
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · simpa only [extrudedBox_normal_lower] using (hu i).1
    · simpa only [extrudedBox_normal_upper] using (hu i).2
    · intro j
      simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hu (i.succAbove j)

theorem extrudedBox_ordered (i : Fin 4) (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j ≤ B.upper j) :
    ∀ k, (extrudedBox i a L B).lower k ≤ (extrudedBox i a L B).upper k := by
  apply (Fin.forall_iff_succAbove (P := fun k =>
    (extrudedBox i a L B).lower k ≤ (extrudedBox i a L B).upper k) i).mpr
  constructor
  · simp only [extrudedBox_normal_lower, extrudedBox_normal_upper]
    exact le_add_of_nonneg_right (Int.natCast_nonneg L)
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB j

/-- A projected rectangular grid carrier lifts to a grid tiling by one
selected original type, with its literal normal endpoints retained. -/
theorem exists_extrudedCarrierGridTiling (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (R : ↥(deleteAxisPalette P i))
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hdiv : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = originalOfProjected P i R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (extrudedBox i a L B).finsetCells := by
  apply exists_multipleGridTiling (extrudedBox i a L B) (originalOfProjected P i R)
    (extrudedBox_ordered i a L B hB)
  apply (Fin.forall_iff_succAbove (P := fun k =>
    ((originalOfProjected P i R).val k : ℤ) ∣
      (extrudedBox i a L B).upper k - (extrudedBox i a L B).lower k) i).mpr
  constructor
  · simp only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
    exact_mod_cast hL (originalOfProjected P i R).val (originalOfProjected P i R).property
  · intro j
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have hR := congrFun (originalOfProjected_projection P i R) j
    change (originalOfProjected P i R).val (i.succAbove j) = R.val j at hR
    rw [hR]
    exact hdiv j

theorem projectedCarrierExtrusion_positive (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (R : ↥(deleteAxisPalette P i))
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hdiv : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion i a L B.finsetCells) := by
  obtain ⟨T, _, hdisj, hcover⟩ := exists_extrudedCarrierGridTiling P i a L hL R B hB hdiv
  exact ⟨T, hdisj, hcover.trans (extrudedRegion_box i a L B).symm⟩

theorem AnchoredBox.latticeBounds_finsetCells {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    B.latticeBounds.finsetCells = B.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, B.latticeBounds_cells, B.mem_finsetCells_iff]

theorem projectedTileExtrusion_positive (P : Finset (Box 4)) (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) (B : AnchoredBox (deleteAxisPalette P i)) :
    FiniteRegionTiling P (extrudedRegion i a L B.finsetCells) := by
  rw [← B.latticeBounds_finsetCells]
  apply projectedCarrierExtrusion_positive P i a L hL B.tile B.latticeBounds
  · intro j
    change B.anchor j ≤ B.anchor j + ((B.tile.val j : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · intro j
    change (B.tile.val j : ℤ) ∣ B.anchor j + ((B.tile.val j : ℕ) : ℤ) - B.anchor j
    rw [add_sub_cancel_left]

theorem extrudedRegion_disjoint (i : Fin 4) (a : ℤ) (L : ℕ) {F G : Finset (Site 3)}
    (hFG : Disjoint F G) : Disjoint (extrudedRegion i a L F) (extrudedRegion i a L G) := by
  apply Finset.disjoint_left.mpr
  intro u huF huG
  exact Finset.disjoint_left.mp hFG ((mem_extrudedRegion i a L F u).mp huF).2.2
    ((mem_extrudedRegion i a L G u).mp huG).2.2

theorem extrudedRegion_biUnion {ι : Type*} (i : Fin 4) (a : ℤ) (L : ℕ)
    (T : Finset ι) (F : ι → Finset (Site 3)) :
    extrudedRegion i a L (T.biUnion F) = T.biUnion (fun t => extrudedRegion i a L (F t)) := by
  classical
  ext u
  simp only [mem_extrudedRegion, Finset.mem_biUnion]
  aesop

/-- A positive finite projected tiling lifts to a positive finite original
tiling, preserving its exact disjoint union through the same normal interval. -/
theorem FiniteRegionTiling.extruded {P : Finset (Box 4)} (i : Fin 4) (a : ℤ) (L : ℕ)
    (hL : ∀ S ∈ P, (S i : ℕ) ∣ L) {F : Finset (Site 3)}
    (hF : FiniteRegionTiling (deleteAxisPalette P i) F) :
    FiniteRegionTiling P (extrudedRegion i a L F) := by
  obtain ⟨T, hdisj, hcover⟩ := hF
  rw [← hcover, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro B hB C hC hBC
    exact extrudedRegion_disjoint i a L (hdisj hB hC hBC)
  · intro B _
    exact projectedTileExtrusion_positive P i a L hL B









end ContinuousRectangleTilings


