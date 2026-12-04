-- Prove2me | Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
-- name    : RectangleTilingsPlacedParticleCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:57.282483+00:00
-- url     : https://prove2.me/theorems/27353f27-a316-555a-a159-120651916784
-- title:
--   RectangleTilingsPlacedParticleCharge

import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Charges of literal particle columns

At a period-aligned stage bottom, a physical square of side congruent to
one has exactly the charge of its primitive canonical column. This
identifies disjoint geometric prefix columns with the positive inventory.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

theorem modEq_phase (M : ℕ+) (z : ℤ) : z ≡ ((phase M z).val : ℤ) [ZMOD (M : ℕ)] := by
  change z % (M : ℕ) = ((phase M z).val : ℤ) % (M : ℕ)
  rw [phase_coe, Int.emod_emod]

def particleSides (side height : ℕ) : Fin 3 → ℕ :=
  Fin.cons (α := fun _ : Fin 3 => ℕ) height (fun _ => side)

def PlacedParticle.prefix (a : ℕ) (start : ℤ) (p : Site 2) (height : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox (anchorAtHeight p start) (particleSides a height)

theorem particlePrefix_eq_tailPrismBox (a : ℕ) (start : ℤ) (p : Site 2) (height : ℕ) :
    PlacedParticle.prefix a start p height = tailPrismBox start height (runGeometryBox p fun _ => a) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [PlacedParticle.prefix, tailPrismBox, particleSides, runGeometryBox]

private theorem primitive_columnCells (p : Site 2) (n : ℕ) :
    (PlacedParticle.prefix 1 0 p n).finsetCells =
      (Finset.range n).image (fun k : ℕ => anchorAtHeight p (k : ℤ)) := by
  rw [particlePrefix_eq_tailPrismBox, ← tailPrismCells_box]
  ext u
  rw [mem_tailPrismCells, Finset.mem_image]
  have hunit : (fun j => u j.succ) ∈ (runGeometryBox p fun _ => 1).finsetCells ↔ tailAnchor u = p := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro h
      funext j
      have hj := h j
      change p j ≤ u j.succ ∧ u j.succ < p j + 1 at hj
      change u j.succ = p j
      omega
    · intro h j
      have h' : u j.succ = p j := congrFun h j
      change p j ≤ u j.succ ∧ u j.succ < p j + 1
      omega
  rw [hunit, zero_add]
  constructor
  · rintro ⟨hlo, hupper, hp⟩
    have hnat := Int.toNat_of_nonneg hlo
    refine ⟨(u 0).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hnat, ← hp, anchorAtHeight_tailAnchor]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr (Finset.mem_range.mp hk), rfl⟩

theorem charge_primitive_column (P : Finset (Box 3)) (M : ℕ+) (t : TypeAtPeriod M) :
    finiteRegionCharge P
      (PlacedParticle.prefix 1 0 (fun i => ((t i.succ).val : ℤ)) (t 0).val).finsetCells =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (columnPolynomial M t) := by
  rw [primitive_columnCells]
  unfold finiteRegionCharge columnPolynomial
  rw [map_sum, Finset.sum_image]
  intro a _ b _ he
  have h : (a : ℤ) = (b : ℤ) := congrFun he 0
  exact Int.ofNat_inj.mp h

/-- The actual prefix in a periodic-height stage has the precise canonical
particle charge, while the region retains its physical sides and endpoints. -/
theorem placed_prefix_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (p : Site 2) (height : ℕ) :
    finiteRegionCharge P (PlacedParticle.prefix a start p height).finsetCells =
      Ideal.Quotient.mk (rectangleChargeIdeal P)
        (columnPolynomial M (atom M (anchorAtHeight p (height : ℤ)))) := by
  let t := atom M (anchorAtHeight p (height : ℤ))
  rw [← charge_primitive_column P M t]
  apply hP.finiteRegionCharge_eq_of_box_modEq_three (M : ℕ) hM
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hstart
    · exact modEq_phase M (p j)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Int.natCast_modEq_iff.mp
      exact modEq_phase M (height : ℤ)
    · exact ha

structure PlacedParticle where
  anchor : Site 2
  height : ℕ

def PlacedParticle.kind (M : ℕ+) (p : PlacedParticle) : TypeAtPeriod M :=
  atom M (anchorAtHeight p.anchor (p.height : ℤ))

def placedInventory {ι : Type*} (M : ℕ+) (indices : Finset ι) (placed : ι → PlacedParticle) :
    Inventory M :=
  indices.val.map (fun i => (placed i).kind M)

def placedPrefixRegion {ι : Type*} (a : ℕ) (start : ℤ)
    (indices : Finset ι) (placed : ι → PlacedParticle) : Finset (Site 3) :=
  indices.biUnion fun i => (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells

/-- Disjoint literal prefixes have exactly the sum of the charges of
their associated positive inventory, with multiplicities retained. -/
theorem placed_inventory_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {ι : Type*}
    (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (indices : Finset ι) (placed : ι → PlacedParticle)
    (hdisj : (indices : Set ι).PairwiseDisjoint
      (fun i => (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells)) :
    finiteRegionCharge P (placedPrefixRegion a start indices placed) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (placedInventory M indices placed)) := by
  have h : finiteRegionCharge P (placedPrefixRegion a start indices placed) =
      ∑ i ∈ indices,
        finiteRegionCharge P (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells := by
    unfold placedPrefixRegion finiteRegionCharge
    exact Finset.sum_biUnion hdisj
  rw [h]
  simp_rw [placed_prefix_charge hP M hM a ha start hstart]
  unfold inventoryPolynomial placedInventory
  change (∑ i ∈ indices, _) =
    Ideal.Quotient.mk (rectangleChargeIdeal P) ((indices.val.map _).map _).sum
  rw [Multiset.map_map, ← Multiset.sum_hom, Multiset.map_map]
  rfl



end ContinuousRectangleTilings.TypedParticle


