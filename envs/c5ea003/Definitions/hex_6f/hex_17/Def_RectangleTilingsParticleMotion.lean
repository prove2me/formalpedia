-- Prove2me | Definitions.hex_6f.hex_17.Def_RectangleTilingsParticleMotion
-- name    : RectangleTilingsParticleMotion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:21.026484+00:00
-- url     : https://prove2.me/theorems/6f17f710-555d-5c63-a038-c9e968b22f95
-- title:
--   RectangleTilingsParticleMotion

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
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_3f.hex_f5.Def_RectangleTilingsRelocation
import Definitions.hex_90.hex_72.Def_RectangleTilingsHoleEventThree
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive fixed-type motion of a three-dimensional particle

A move leaves a lower prefix at the old footprint and an upper tail at
the new footprint. The two complementary strips retain the same literal
displacement as a periodic side, and they tile separately.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

private theorem motionRegion_partition (base input output : Finset (Site 2))
    (start : ℤ) (low high : ℕ) :
    let bottom := tailPrismCells start low (base \ input)
    let top := tailPrismCells (start + (low : ℤ)) high (base \ output)
    let reserved := tailPrismCells start low input ∪
      tailPrismCells (start + (low : ℤ)) high output
    Disjoint bottom top ∧
      bottom ∪ top = tailPrismCells start (low + high) base \ reserved := by
  classical
  dsimp only
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hb ht
    have hl := (mem_tailPrismCells _ _ _ u).mp hb
    have hh := (mem_tailPrismCells _ _ _ u).mp ht
    omega
  · ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_tailPrismCells, Nat.cast_add]
    constructor
    · rintro (⟨hla, hlu, hbase, hi⟩ | ⟨hha, hhu, hbase, ho⟩)
      · refine ⟨⟨hla, by omega, hbase⟩, ?_⟩
        rintro (⟨_, _, he⟩ | ⟨hh, _, _⟩)
        · exact hi he
        · omega
      · refine ⟨⟨by omega, by omega, hbase⟩, ?_⟩
        rintro (⟨_, hl, _⟩ | ⟨_, _, he⟩)
        · omega
        · exact ho he
    · rintro ⟨⟨hl, hh, hb⟩, hn⟩
      by_cases h : u 0 < start + (low : ℤ)
      · exact Or.inl ⟨hl, h, hb, fun hi => hn (Or.inl ⟨hl, h, hi⟩)⟩
      · exact Or.inr ⟨by omega, by omega, hb,
          fun ho => hn (Or.inr ⟨by omega, by omega, ho⟩)⟩

theorem left_right_base_strips {B : HalfOpenLatticeBox 2} (axis : Fin 2) (D : ℕ)
    (hba : B.lower axis ≤ B.upper axis) :
    let moved := B.translate (Pi.single axis (D : ℤ))
    let sweep := B.axisSlab axis (B.lower axis) (B.upper axis + (D : ℤ))
    let left := B.axisSlab axis (B.lower axis) (B.lower axis + (D : ℤ))
    let right := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
    B.finsetCells ⊆ sweep.finsetCells ∧ moved.finsetCells ⊆ sweep.finsetCells ∧
      sweep.finsetCells \ B.finsetCells = right.finsetCells ∧
      sweep.finsetCells \ moved.finsetCells = left.finsetCells := by
  let moved := B.translate (Pi.single axis (D : ℤ))
  let sweep := B.axisSlab axis (B.lower axis) (B.upper axis + (D : ℤ))
  let left := B.axisSlab axis (B.lower axis) (B.lower axis + (D : ℤ))
  let right := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
  have hshift : moved = B.axisSlab axis (B.lower axis + (D : ℤ)) (B.upper axis + (D : ℤ)) := by
    calc
      _ = (B.axisSlab axis (B.lower axis) (B.upper axis)).translate (Pi.single axis (D : ℤ)) := by simp [moved]
      _ = _ := B.translate_axisSlab_single axis _ _ _
  have heB : B.finsetCells ∪ right.finsetCells = sweep.finsetCells := by
    have he := B.axisSlab_finsetCells_split axis (B.lower axis) (B.upper axis)
      (B.upper axis + (D : ℤ)) hba (le_add_of_nonneg_right (Int.natCast_nonneg D))
    rwa [HalfOpenLatticeBox.axisSlab_eq_self] at he
  have hdB : Disjoint B.finsetCells right.finsetCells := by
    have he := B.axisSlab_finsetCells_disjoint axis (B.lower axis) (B.upper axis)
      (B.upper axis + (D : ℤ))
    rwa [HalfOpenLatticeBox.axisSlab_eq_self] at he
  have heM : left.finsetCells ∪ moved.finsetCells = sweep.finsetCells := by
    rw [hshift]
    exact B.axisSlab_finsetCells_split axis (B.lower axis) (B.lower axis + (D : ℤ))
      (B.upper axis + (D : ℤ)) (le_add_of_nonneg_right (Int.natCast_nonneg D)) (by omega)
  have hdM : Disjoint left.finsetCells moved.finsetCells := by
    rw [hshift]
    exact B.axisSlab_finsetCells_disjoint axis (B.lower axis) (B.lower axis + (D : ℤ))
      (B.upper axis + (D : ℤ))
  refine ⟨heB ▸ Finset.subset_union_left, heM ▸ Finset.subset_union_right, ?_, ?_⟩
  · rw [← heB]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun h => h.1.resolve_left h.2
    · exact fun h => ⟨Or.inr h, fun he => Finset.disjoint_left.mp hdB he h⟩
  · rw [← heM]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun h => h.1.resolve_right h.2
    · exact fun h => ⟨Or.inl h, fun he => Finset.disjoint_left.mp hdM h he⟩

/-- Both directions of a fixed-type particle move have positive tilings
of the swept carrier after the two prescribed holes are omitted. -/
theorem TwoAxisCondition.exists_fixedTypeMotion_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (B : HalfOpenLatticeBox 2) (axis : Fin 2) (D low high : ℕ) (start : ℤ),
      (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      cutoff ≤ D → M ∣ D → cutoff ≤ low → cutoff ≤ high →
      let moved := B.translate (Pi.single axis (D : ℤ))
      let sweep := B.axisSlab axis (B.lower axis) (B.upper axis + (D : ℤ))
      let stage := tailPrismCells start (low + high) sweep.finsetCells
      FiniteRegionTiling P (stage \ (tailPrismCells start low B.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high moved.finsetCells)) ∧
      FiniteRegionTiling P (stage \ (tailPrismCells start low moved.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high B.finsetCells)) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, fun B axis D low high start hB hD hMD hlo hhi => ?_⟩
  let moved := B.translate (Pi.single axis (D : ℤ))
  let sweep := B.axisSlab axis (B.lower axis) (B.upper axis + (D : ℤ))
  let left := B.axisSlab axis (B.lower axis) (B.lower axis + (D : ℤ))
  let right := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
  have hOrd : B.lower axis ≤ B.upper axis :=
    sub_nonneg.mp ((Int.natCast_nonneg cutoff).trans (hB axis))
  obtain ⟨_, _, heB, heM⟩ := left_right_base_strips axis D hOrd
  have hPrism (a : ℤ) (n : ℕ) (hn : cutoff ≤ n) (x : ℤ) :
      FiniteRegionTiling P
        (tailPrismCells a n (B.axisSlab axis x (x + (D : ℤ))).finsetCells) := by
    rw [tailPrismCells_box]
    apply hfill
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [tailPrismBox] using (Int.ofNat_le.mpr hn)
      · by_cases hj : j = axis
        · subst j
          simpa [tailPrismBox, HalfOpenLatticeBox.axisSlab] using (Int.ofNat_le.mpr hD)
        · simp only [tailPrismBox, Fin.cons_succ, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
          exact hB j
    · refine ⟨axis.succ, ?_⟩
      have hd : (M : ℤ) ∣ (D : ℤ) := by exact_mod_cast hMD
      simpa [tailPrismBox, HalfOpenLatticeBox.axisSlab] using hd
  have hchoose (input output : Finset (Site 2))
      (hb : FiniteRegionTiling P (tailPrismCells start low (sweep.finsetCells \ input)))
      (ht : FiniteRegionTiling P (tailPrismCells (start + (low : ℤ)) high (sweep.finsetCells \ output))) :
      FiniteRegionTiling P (tailPrismCells start (low + high) sweep.finsetCells \
        (tailPrismCells start low input ∪ tailPrismCells (start + (low : ℤ)) high output)) := by
    obtain ⟨hd, he⟩ := motionRegion_partition sweep.finsetCells input output start low high
    rw [← he]
    exact hb.union ht hd
  refine ⟨hchoose B.finsetCells moved.finsetCells ?_ ?_,
    hchoose moved.finsetCells B.finsetCells ?_ ?_⟩
  · rw [heB]
    exact hPrism start low hlo (B.upper axis)
  · rw [heM]
    exact hPrism (start + (low : ℤ)) high hhi (B.lower axis)
  · rw [heM]
    exact hPrism start low hlo (B.lower axis)
  · rw [heB]
    exact hPrism (start + (low : ℤ)) high hhi (B.upper axis)

end ContinuousRectangleTilings


