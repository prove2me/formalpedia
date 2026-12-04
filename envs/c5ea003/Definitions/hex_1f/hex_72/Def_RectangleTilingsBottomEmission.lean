-- Prove2me | Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
-- name    : RectangleTilingsBottomEmission
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:26:11.502759+00:00
-- url     : https://prove2.me/theorems/1f72a703-987a-54c5-9107-97bc1f040d25
-- title:
--   RectangleTilingsBottomEmission

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Literal bottom-port emission

Each bottom hole occupies the prefix of its own footprint prism. The
remaining height on that footprint is reserved as the outgoing tail.
The protected background supports the positive filling between ports.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def bottomPortHoles {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) : Finset (Site 3) :=
  ports.biUnion fun p => tailPrismCells start (depth p) (F p).finsetCells

def bottomPortTails {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) (height : ℕ) : Finset (Site 3) :=
  ports.biUnion fun p =>
    tailPrismCells (start + (depth p : ℤ)) (height - depth p) (F p).finsetCells

/-- Prepared clearance of the original bottom-port footprints in the base. -/
structure BottomPortClearance {ι : Type} (C : ℕ) (B : HalfOpenLatticeBox 2)
    (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2) : Prop where
  baseThick : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i
  nested : ∀ p ∈ ports, (F p).IsNestedIn B
  portThick : ∀ p ∈ ports, ∀ i, (C : ℤ) ≤ (F p).upper i - (F p).lower i
  lowerGap : ∀ p ∈ ports, ∀ i,
    (F p).lower i = B.lower i ∨ (C : ℤ) ≤ (F p).lower i - B.lower i
  upperGap : ∀ p ∈ ports, ∀ i,
    (F p).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (F p).upper i
  separated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (F p).SeparatedBy (F q) (6 * (C : ℤ))

theorem BottomPortClearance.pairwiseDisjoint {ι : Type} {C : ℕ} {B : HalfOpenLatticeBox 2}
    {ports : Finset ι} {F : ι → HalfOpenLatticeBox 2} (h : BottomPortClearance C B ports F) :
    (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells) := by
  intro p hp q hq hpq
  exact (h.separated p hp q hq hpq).disjoint_finsetCells (by positivity)



/-- The bottom holes and outgoing tails partition their full-height
footprint prisms. -/
theorem bottomPort_partition {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) (height : ℕ)
    (hD : (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells))
    (hdepth : ∀ p ∈ ports, depth p ≤ height) :
    Disjoint (bottomPortHoles ports F depth start) (bottomPortTails ports F depth start height) ∧
      bottomPortHoles ports F depth start ∪ bottomPortTails ports F depth start height =
        tailPrismCells start height (ports.biUnion fun p => (F p).finsetCells) := by
  classical
  have hLocal (p : ι) :=
    tailPrismCells_append (F p).finsetCells start (depth p) (height - depth p)
  refine ⟨?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : p = q
    · subst q
      exact Finset.disjoint_left.mp (hLocal p).1 hu hv
    · exact Finset.disjoint_left.mp (hD hp hq he)
        ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  · have hFull (p : ι) (hp : p ∈ ports) :
        tailPrismCells start (depth p) (F p).finsetCells ∪
          tailPrismCells (start + (depth p : ℤ)) (height - depth p) (F p).finsetCells =
          tailPrismCells start height (F p).finsetCells := by
      simpa only [Nat.add_sub_of_le (hdepth p hp)] using (hLocal p).2
    ext u
    constructor
    · intro hu
      have hLift (p : ι) (hp : p ∈ ports) (hu : u ∈ tailPrismCells start height (F p).finsetCells) :
          u ∈ tailPrismCells start height (ports.biUnion fun p => (F p).finsetCells) := by
        obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, Finset.mem_biUnion.mpr ⟨p, hp, hf⟩⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact hLift p hp ((hFull p hp) ▸ Finset.mem_union_left _ hu)
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact hLift p hp ((hFull p hp) ▸ Finset.mem_union_right _ hu)
    · intro hu
      obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.mp hf
      have hu' := (mem_tailPrismCells start height (F p).finsetCells u).mpr ⟨hl, hh, hf⟩
      rw [← hFull p hp] at hu'
      rcases Finset.mem_union.mp hu' with hu' | hu'
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hu'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hu'⟩)

/-- A positive filling of the literal complement and the charge of the
physical tails, at any admissible period-divisible stage height. -/
theorem TwoAxisCondition.exists_bottomPortEmission_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, (R 0 : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (start : ℤ) (height : ℕ),
      BottomPortClearance C B ports F → (∀ p ∈ ports, depth p ≤ height) → M ∣ height →
        let holes := bottomPortHoles ports F depth start
        let tails := bottomPortTails ports F depth start height
        Disjoint holes tails ∧
          FiniteRegionTiling P (tailPrismCells start height B.finsetCells \ (holes ∪ tails)) ∧
          finiteRegionCharge P tails = -finiteRegionCharge P holes := by
  classical
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_three M hM
  refine ⟨C, hC, fun B ports F depth start height hG hDepth hHeight => ?_⟩
  let holes := bottomPortHoles ports F depth start
  let tails := bottomPortTails ports F depth start height
  let footprint := ports.biUnion fun p => (F p).finsetCells
  let full := tailPrismCells start height B.finsetCells
  obtain ⟨hD, hUnion⟩ := bottomPort_partition ports F depth start height hG.pairwiseDisjoint hDepth
  have hSub : holes ∪ tails ⊆ full := by
    rw [hUnion]
    intro u hu
    obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.mp hf
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, (hG.nested p hp).finsetCells_subset hf⟩
  have hComp : full \ (holes ∪ tails) = tailPrismCells start height (B.finsetCells \ footprint) := by
    rw [hUnion]
    ext u
    simp only [full, Finset.mem_sdiff, mem_tailPrismCells]
    constructor
    · rintro ⟨⟨hl, hh, hb⟩, h⟩
      exact ⟨hl, hh, hb, fun hf => h ⟨hl, hh, hf⟩⟩
    · rintro ⟨hl, hh, hb, hf⟩
      exact ⟨⟨hl, hh, hb⟩, fun h => hf h.2.2⟩
  have hExt : FiniteRegionTiling P (full \ (holes ∪ tails)) := by
    rw [hComp]
    exact hfill B ports F hG.baseThick hG.nested hG.portThick hG.lowerGap hG.upperGap hG.separated
      start height hHeight
  have hFull : FiniteRegionTiling P full := by
    simpa [full] using hfill B (∅ : Finset Unit) (fun _ => B) hG.baseThick (by simp) (by simp)
      (by simp) (by simp) (by simp) start height hHeight
  have hReserve : finiteRegionCharge P (holes ∪ tails) = 0 := by
    have h := finiteRegionCharge_sdiff_of_subset P full (holes ∪ tails) hSub
    rw [hExt.charge_eq_zero, hFull.charge_eq_zero, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  rw [finiteRegionCharge_union P holes tails hD] at hReserve
  exact ⟨hD, hExt, eq_neg_of_add_eq_zero_right hReserve⟩

open ParticleBoundaryStages TypedParticle





theorem bottomPortBoundary_inventory_charge {ι : Type} {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (start : ℤ)
    {a : ℕ} (ha : Nat.ModEq (M : ℕ) a 1) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (S : Boundary a) (hPrefix : S.prefix start = bottomPortHoles ports F depth start) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (bottomPortHoles ports F depth start) := by
  rw [← hPrefix, S.prefix_eq_placedPrefixRegion]
  symm
  apply placed_inventory_charge hP M hM a ha start hstart
  intro p hp q hq hpq
  simp only [particlePrefix_eq_tailPrismBox, ← tailPrismCells_box]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (S.disjoint hp hq hpq)
    ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2

/-- A bounded period-divisible stage height leaves the prescribed
vertical clearance above every original port. -/
theorem exists_bottomPortEmissionHeight {ι : Type} (ports : Finset ι) (depth : ι → ℕ)
    (M upper margin : ℕ) (hM : 0 < M) (hDepth : ∀ p ∈ ports, depth p ≤ upper) :
    ∃ height : ℕ, M ∣ height ∧ upper + margin ≤ height ∧ height < upper + margin + M ∧
      ∀ p ∈ ports, depth p + margin ≤ height := by
  let H := roundUpMultiple M ((upper + margin : ℕ) : ℤ)
  obtain ⟨hDiv, hLo, hHi⟩ := roundUpMultiple_spec hM ((upper + margin : ℕ) : ℤ)
  have hNonneg : 0 ≤ H := (Int.natCast_nonneg _).trans hLo
  have hc : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hNonneg
  have hLo' : upper + margin ≤ H.toNat := by
    apply Int.ofNat_le.mp
    rw [hc]
    exact hLo
  refine ⟨H.toNat, ?_, hLo', ?_, fun p hp => (Nat.add_le_add_right (hDepth p hp) margin).trans hLo'⟩
  · exact Int.natCast_dvd_natCast.mp (hc.symm ▸ hDiv)
  · apply Int.ofNat_lt.mp
    rw [hc, Nat.cast_add]
    exact hHi



end ContinuousRectangleTilings


