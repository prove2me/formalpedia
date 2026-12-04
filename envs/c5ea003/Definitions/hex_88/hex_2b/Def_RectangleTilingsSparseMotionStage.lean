-- Prove2me | Definitions.hex_88.hex_2b.Def_RectangleTilingsSparseMotionStage
-- name    : RectangleTilingsSparseMotionStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:57.346164+00:00
-- url     : https://prove2.me/theorems/882b558e-2fb0-5c68-946d-273a4ae062ff
-- title:
--   RectangleTilingsSparseMotionStage

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6f.hex_17.Def_RectangleTilingsParticleMotion
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive sparse particle stages

One rectangle is reserved for the literal sweep, while stationary
particles reserve their entire columns during the stage. The punctured
background fills the exterior and the two motion strips fill the sweep.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem assemble_particle_sweep {P : Finset (Box 3)}
    (base obstacles sweep : Finset (Site 2)) (reserved : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hsweep : sweep ⊆ base) (hdisj : Disjoint sweep obstacles)
    (hback : FiniteRegionTiling P (tailPrismCells start height (base \ (sweep ∪ obstacles))))
    (hmove : FiniteRegionTiling P (tailPrismCells start height sweep \ reserved))
    (hreserved : reserved ⊆ tailPrismCells start height sweep) :
    FiniteRegionTiling P
      (tailPrismCells start height base \ (tailPrismCells start height obstacles ∪ reserved)) := by
  have hd : Disjoint (tailPrismCells start height (base \ (sweep ∪ obstacles)))
      (tailPrismCells start height sweep \ reserved) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hx := ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    have hy := ((mem_tailPrismCells _ _ _ u).mp (Finset.mem_sdiff.mp hv).1).2.2
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hy)
  have hc :
      tailPrismCells start height (base \ (sweep ∪ obstacles)) ∪
        (tailPrismCells start height sweep \ reserved) =
      tailPrismCells start height base \ (tailPrismCells start height obstacles ∪ reserved) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_tailPrismCells]
    constructor
    · rintro (⟨hla, hlu, hb, hn⟩ | ⟨⟨hla, hlu, hs⟩, hn⟩)
      · refine ⟨⟨hla, hlu, hb⟩, ?_⟩
        rintro (⟨_, _, ho⟩ | hr)
        · exact hn (Or.inr ho)
        · exact hn (Or.inl ((mem_tailPrismCells _ _ _ u).mp (hreserved hr)).2.2)
      · refine ⟨⟨hla, hlu, hsweep hs⟩, ?_⟩
        rintro (⟨_, _, ho⟩ | hr)
        · exact Finset.disjoint_left.mp hdisj hs ho
        · exact hn hr
    · rintro ⟨⟨hla, hlu, hb⟩, hn⟩
      by_cases hs : (fun j : Fin 2 => u j.succ) ∈ sweep
      · exact Or.inr ⟨⟨hla, hlu, hs⟩, fun hr => hn (Or.inr hr)⟩
      · refine Or.inl ⟨hla, hlu, hb, ?_⟩
        rintro (hs' | ho)
        · exact hs hs'
        · exact hn (Or.inl ⟨hla, hlu, ho⟩)
  rw [← hc]
  exact hback.union hmove hd

theorem tailPrismCells_two_reserves {base input output : Finset (Site 2)}
    (hi : input ⊆ base) (ho : output ⊆ base) (start : ℤ) (low high : ℕ) :
    tailPrismCells start low input ∪ tailPrismCells (start + (low : ℤ)) high output ⊆
      tailPrismCells start (low + high) base := by
  intro u hu
  rw [Finset.mem_union] at hu
  rcases hu with hu | hu
  · obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, by omega, hi hb⟩
  · obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by omega, ho hb⟩

/-- A residue-preserving move can be made in either direction in a
literal periodic stage, with an arbitrary finite family of separated
stationary columns. The only unfilled sites are precisely the old lower
prefix, the new upper tail, and those stationary columns. -/
theorem TwoAxisCondition.exists_sparseMotionStage_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base source : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (axis : Fin 2) (D low high : ℕ) (start : ℤ),
      let moved := source.translate (Pi.single axis (D : ℤ))
      let sweep := source.axisSlab axis (source.lower axis) (source.upper axis + (D : ℤ))
      let holes : Option ι → HalfOpenLatticeBox 2 := fun tag => tag.elim sweep stationary
      let tags : Finset (Option ι) :=
        Finset.cons none (T.map ⟨some, Option.some_injective ι⟩) (by simp)
      (∀ i, (C : ℤ) ≤ base.upper i - base.lower i) →
      (∀ i, (C : ℤ) ≤ source.upper i - source.lower i) →
      C ≤ D → M ∣ D → C ≤ low → C ≤ high → M ∣ low + high →
      (∀ t ∈ tags, (holes t).IsNestedIn base) →
      (∀ t ∈ T, ∀ i, (C : ℤ) ≤ (stationary t).upper i - (stationary t).lower i) →
      (∀ t ∈ tags, ∀ i, (holes t).lower i = base.lower i ∨
        (C : ℤ) ≤ (holes t).lower i - base.lower i) →
      (∀ t ∈ tags, ∀ i, (holes t).upper i = base.upper i ∨
        (C : ℤ) ≤ base.upper i - (holes t).upper i) →
      (∀ t ∈ tags, ∀ s ∈ tags, t ≠ s → (holes t).SeparatedBy (holes s) (6 * (C : ℤ))) →
      let stage := tailPrismCells start (low + high) base.finsetCells
      let others := tailPrismCells start (low + high) (T.biUnion fun t => (stationary t).finsetCells)
      FiniteRegionTiling P (stage \ (others ∪ (tailPrismCells start low source.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high moved.finsetCells))) ∧
      FiniteRegionTiling P (stage \ (others ∪ (tailPrismCells start low moved.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high source.finsetCells))) := by
  classical
  obtain ⟨CB, hCB, hbackground⟩ := hP.exists_periodicPuncturedBackground_three M (fun R hR => hM R hR 0)
  obtain ⟨CM, hmotion⟩ := hP.exists_fixedTypeMotion_threshold M hM
  let C := max CB CM
  have hBC : (CB : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hMC : CM ≤ C := le_max_right _ _
  refine ⟨C, hCB.trans_le (le_max_left _ _), ?_⟩
  intro ι base source T stationary axis D low high start
  dsimp only
  intro hbase hsource hD hMD hlo hhi hH hnest hthick hleft hright hsep
  let moved := source.translate (Pi.single axis (D : ℤ))
  let sweep := source.axisSlab axis (source.lower axis) (source.upper axis + (D : ℤ))
  let holes : Option ι → HalfOpenLatticeBox 2 := fun tag => tag.elim sweep stationary
  let tags : Finset (Option ι) :=
    Finset.cons none (T.map ⟨some, Option.some_injective ι⟩) (by simp)
  let obstacles := T.biUnion fun t => (stationary t).finsetCells
  have hmemnone : none ∈ tags := by simp [tags]
  have hmemsome (t : ι) (ht : t ∈ T) : some t ∈ tags := by simpa [tags] using ht
  have hcuts : tags.biUnion (fun o => (holes o).finsetCells) = sweep.finsetCells ∪ obstacles := by
    ext x
    constructor
    · intro hx
      obtain ⟨_ | t, ho, hxo⟩ := Finset.mem_biUnion.mp hx
      · exact Finset.mem_union_left _ hxo
      · have ht : t ∈ T := by
          simpa [tags] using ho
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, hxo⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_biUnion.mpr ⟨none, hmemnone, hx⟩
      · obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨some t, hmemsome t ht, hxt⟩
  have hwidth : ∀ i, (C : ℤ) ≤ sweep.upper i - sweep.lower i := by
    intro i
    have hi := hsource i
    by_cases he : i = axis
    · subst i
      simp [sweep, HalfOpenLatticeBox.axisSlab]
      omega
    · simpa [sweep, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hi
  have hback := hbackground base tags holes (fun i => hBC.trans (hbase i)) hnest
    (fun o ho i => by
      cases o with
      | none => exact hBC.trans (hwidth i)
      | some t => exact hBC.trans (hthick t (by simpa [tags] using ho) i))
    (fun o ho i => (hleft o ho i).imp id hBC.trans)
    (fun o ho i => (hright o ho i).imp id hBC.trans)
    (fun o ho o' ho' hne => by
      obtain ⟨i, h | h⟩ := hsep o ho o' ho' hne
      · change (holes o).upper i + 6 * (C : ℤ) ≤ (holes o').lower i at h
        exact ⟨i, Or.inl (by omega)⟩
      · change (holes o').upper i + 6 * (C : ℤ) ≤ (holes o).lower i at h
        exact ⟨i, Or.inr (by omega)⟩)
    start (low + high) hH
  rw [hcuts] at hback
  have hsub : sweep.finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have h := hnest none hmemnone i
    change base.lower i ≤ sweep.lower i ∧ sweep.lower i ≤ sweep.upper i ∧
      sweep.upper i ≤ base.upper i at h
    have hi := (sweep.mem_finsetCells_iff u).mp hu i
    exact ⟨h.1.trans hi.1, hi.2.trans_le h.2.2⟩
  have hds : Disjoint sweep.finsetCells obstacles := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp ho
    have hs : sweep.SeparatedBy (stationary t) (6 * (C : ℤ)) :=
      hsep none hmemnone (some t) (hmemsome t ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells (by positivity)) hu hut
  have hsrc : source.finsetCells ⊆ sweep.finsetCells := by
    intro u hu
    apply (sweep.mem_finsetCells_iff u).mpr
    intro i
    have h := (source.mem_finsetCells_iff u).mp hu i
    by_cases he : i = axis
    · subst i
      simp [sweep, HalfOpenLatticeBox.axisSlab]
      omega
    · simpa [sweep, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h
  have hmov : moved.finsetCells ⊆ sweep.finsetCells := by
    intro u hu
    apply (sweep.mem_finsetCells_iff u).mpr
    intro i
    have h := (moved.mem_finsetCells_iff u).mp hu i
    by_cases he : i = axis
    · subst i
      simp [moved, HalfOpenLatticeBox.translate] at h
      simp [sweep, HalfOpenLatticeBox.axisSlab]
      omega
    · simpa [sweep, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he, moved,
        HalfOpenLatticeBox.translate, Pi.single_eq_of_ne he] using h
  have hmotion' := hmotion source axis D low high start
    (fun i => (Int.ofNat_le.mpr hMC).trans (hsource i)) (hMC.trans hD) hMD (hMC.trans hlo) (hMC.trans hhi)
  exact ⟨assemble_particle_sweep _ _ _ _ _ _ hsub hds hback hmotion'.1
      (tailPrismCells_two_reserves hsrc hmov _ _ _),
    assemble_particle_sweep _ _ _ _ _ _ hsub hds hback hmotion'.2
      (tailPrismCells_two_reserves hmov hsrc _ _ _)⟩

end ContinuousRectangleTilings


