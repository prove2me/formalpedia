-- Prove2me | Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
-- name    : RectangleTilingsParticleBoundaryStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:40.704483+00:00
-- url     : https://prove2.me/theorems/acc7930b-d821-558f-af15-41aa5c3a819d
-- title:
--   RectangleTilingsParticleBoundaryStages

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
import Mathlib.Tactic.FinCases
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Literal typed particle boundaries and positive composition

A boundary retains a finite set of distinct square anchors and each literal
type height. Positive joins fill every matched internal tail/prefix pair.
Composition retains the two outer reserves and any separately protected
physical holes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetours

structure Boundary (a : ℕ) where
  anchors : Finset (Site 2)
  height : Site 2 → ℕ
  disjoint : (anchors : Set (Site 2)).PairwiseDisjoint (fun p => (square a p).finsetCells)

def Boundary.prefix {a : ℕ} (S : Boundary a) (start : ℤ) : Finset (Site 3) :=
  S.anchors.biUnion fun p => tailPrismCells start (S.height p) (square a p).finsetCells

def Boundary.tail {a : ℕ} (S : Boundary a) (start : ℤ) (H : ℕ) : Finset (Site 3) :=
  S.anchors.biUnion fun p =>
    tailPrismCells (start + (S.height p : ℤ)) (H - S.height p) (square a p).finsetCells

def Boundary.shiftHeight {a : ℕ} (S : Boundary a) (H : ℕ) : Boundary a :=
  { S with height := fun p => H + S.height p }

def Boundary.Fits {a : ℕ} (S : Boundary a) (base : Finset (Site 2)) (H : ℕ) : Prop :=
  ∀ p ∈ S.anchors, S.height p ≤ H ∧ (square a p).finsetCells ⊆ base

def PhaseMatched {a : ℕ} (M : ℕ) (S T : Boundary a) : Prop :=
  S.anchors = T.anchors ∧ ∀ p ∈ S.anchors, Nat.ModEq M (S.height p) (T.height p)

def joinRegion {a : ℕ} (S T : Boundary a) (start : ℤ) (H : ℕ) : Finset (Site 3) :=
  S.tail start H ∪ T.prefix (start + (H : ℤ))

theorem Boundary.prefix_eq_placedPrefixRegion {a : ℕ} (S : Boundary a) (start : ℤ) :
    S.prefix start = TypedParticle.placedPrefixRegion a start S.anchors
      (fun p => ⟨p, S.height p⟩) := by
  unfold Boundary.prefix TypedParticle.placedPrefixRegion
  apply Finset.biUnion_congr rfl
  intro p _
  rw [TypedParticle.particlePrefix_eq_tailPrismBox, ← tailPrismCells_box]
  rfl

theorem Boundary.prefix_subset {a : ℕ} {S : Boundary a} {base : Finset (Site 2)} {H : ℕ}
    (h : S.Fits base H) (start : ℤ) : S.prefix start ⊆ tailPrismCells start H base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
  have hh' : (S.height p : ℤ) ≤ H := by exact_mod_cast (h p hp).1
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, by omega, (h p hp).2 hb⟩

theorem Boundary.tail_subset {a : ℕ} {S : Boundary a} {base : Finset (Site 2)} {H : ℕ}
    (h : S.Fits base H) (start : ℤ) : S.tail start H ⊆ tailPrismCells start H base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
  have hc := Nat.cast_sub (R := ℤ) (h p hp).1
  have hp0 := Int.natCast_nonneg (S.height p)
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by omega, (h p hp).2 hb⟩

theorem Boundary.prefix_tail_disjoint {a : ℕ} (S : Boundary a) (start : ℤ) (H : ℕ) :
    Disjoint (S.prefix start) (S.tail start H) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  have hu' := (mem_tailPrismCells _ _ _ u).mp hu
  have hv' := (mem_tailPrismCells _ _ _ u).mp hv
  by_cases he : p = q
  · subst q
    exact (not_lt_of_ge hv'.1) hu'.2.1
  · exact Finset.disjoint_left.mp (S.disjoint hp hq he) hu'.2.2 hv'.2.2

/-- Re-express the unchanged physical final tail relative to the first
stage's lower endpoint. Its literal type cut is shifted by H. -/
theorem Boundary.tail_shiftHeight {a : ℕ} (S : Boundary a) (start : ℤ) (H K : ℕ) :
    (S.shiftHeight H).tail start (H + K) = S.tail (start + (H : ℤ)) K := by
  simp only [Boundary.tail, Boundary.shiftHeight, Nat.add_sub_add_left, Nat.cast_add, add_assoc]

theorem Boundary.fits_shiftHeight {a K : ℕ} {S : Boundary a} {base : Finset (Site 2)}
    (h : S.Fits base K) (H : ℕ) : (S.shiftHeight H).Fits base (H + K) := by
  intro p hp
  exact ⟨Nat.add_le_add_left (h p hp).1 H, (h p hp).2⟩

theorem PhaseMatched.shiftHeight_left {a : ℕ} {M H : ℕ} {S T : Boundary a}
    (h : PhaseMatched M S T) (hMH : M ∣ H) : PhaseMatched M (S.shiftHeight H) T := by
  refine ⟨h.1, fun p hp => ?_⟩
  have hperiod : Nat.ModEq M H 0 := Nat.modEq_zero_iff_dvd.mpr hMH
  simpa only [Boundary.shiftHeight, zero_add] using hperiod.add (h.2 p hp)

theorem joinRegion_eq_biUnion {a M : ℕ} {S T : Boundary a} (h : PhaseMatched M S T)
    (start : ℤ) (H : ℕ) :
    joinRegion S T start H = S.anchors.biUnion (fun p =>
      tailPrismCells (start + (S.height p : ℤ)) (H - S.height p) (square a p).finsetCells ∪
        tailPrismCells (start + (H : ℤ)) (T.height p) (square a p).finsetCells) := by
  classical
  unfold joinRegion Boundary.tail Boundary.prefix
  rw [← h.1]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, hp, Or.inl hu⟩
    · exact ⟨p, hp, Or.inr hu⟩
  · rintro ⟨p, hp, hu | hu⟩
    · exact Or.inl ⟨p, hp, hu⟩
    · exact Or.inr ⟨p, hp, hu⟩



private theorem composition_proposition (s1 s2 e1 e2 i1 o1 i2 o2 : Prop)
    (he1 : e1 → s1) (he2 : e2 → s2) (hi1 : i1 → s1) (ho1 : o1 → s1)
    (hi2 : i2 → s2) (ho2 : o2 → s2) (hs : s1 → ¬s2) (hr1 : i1 → ¬o1) (hr2 : i2 → ¬o2) :
    ((s1 ∧ ¬(e1 ∨ (i1 ∨ o1))) ∨ (s2 ∧ ¬(e2 ∨ (i2 ∨ o2)))) ∨ ((o1 ∨ i2) ∧ ¬(e1 ∨ e2)) ↔
      (s1 ∨ s2) ∧ ¬((e1 ∨ e2) ∨ (i1 ∨ o2)) := by
  tauto

/-- Pure finite-region composition, retaining extra physical holes on
either side. Only the unprotected part of the internal join is filled. -/
theorem compose_filled_regions {P : Finset (Box 3)}
    (S1 S2 E1 E2 I1 O1 I2 O2 : Finset (Site 3))
    (hS : Disjoint S1 S2) (hE1 : E1 ⊆ S1) (hE2 : E2 ⊆ S2)
    (hI1 : I1 ⊆ S1) (hO1 : O1 ⊆ S1) (hI2 : I2 ⊆ S2) (hO2 : O2 ⊆ S2)
    (hIO1 : Disjoint I1 O1) (hIO2 : Disjoint I2 O2)
    (hA : FiniteRegionTiling P (S1 \ (E1 ∪ (I1 ∪ O1))))
    (hB : FiniteRegionTiling P (S2 \ (E2 ∪ (I2 ∪ O2))))
    (hJ : FiniteRegionTiling P ((O1 ∪ I2) \ (E1 ∪ E2))) :
    FiniteRegionTiling P ((S1 ∪ S2) \ ((E1 ∪ E2) ∪ (I1 ∪ O2))) := by
  classical
  let A := S1 \ (E1 ∪ (I1 ∪ O1))
  let B := S2 \ (E2 ∪ (I2 ∪ O2))
  let J := (O1 ∪ I2) \ (E1 ∪ E2)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hS (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1
  have hAJ : Disjoint A J := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨hus, hno⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with ho | hi
    · exact hno (Finset.mem_union_right _ (Finset.mem_union_right _ ho))
    · exact Finset.disjoint_left.mp hS hus (hI2 hi)
  have hBJ : Disjoint B J := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨hus, hno⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with ho | hi
    · exact Finset.disjoint_left.mp hS (hO1 ho) hus
    · exact hno (Finset.mem_union_right _ (Finset.mem_union_left _ hi))
  have he : (A ∪ B) ∪ J = (S1 ∪ S2) \ ((E1 ∪ E2) ∪ (I1 ∪ O2)) := by
    ext u
    have he1 : u ∈ E1 → u ∈ S1 := fun hu => hE1 hu
    have he2 : u ∈ E2 → u ∈ S2 := fun hu => hE2 hu
    have hi1 : u ∈ I1 → u ∈ S1 := fun hu => hI1 hu
    have ho1 : u ∈ O1 → u ∈ S1 := fun hu => hO1 hu
    have hi2 : u ∈ I2 → u ∈ S2 := fun hu => hI2 hu
    have ho2 : u ∈ O2 → u ∈ S2 := fun hu => hO2 hu
    have hs : u ∈ S1 → u ∉ S2 := fun hu hv => Finset.disjoint_left.mp hS hu hv
    have hr1 : u ∈ I1 → u ∉ O1 := fun hu hv => Finset.disjoint_left.mp hIO1 hu hv
    have hr2 : u ∈ I2 → u ∉ O2 := fun hu hv => Finset.disjoint_left.mp hIO2 hu hv
    simp only [A, B, J, Finset.mem_union, Finset.mem_sdiff]
    exact composition_proposition _ _ _ _ _ _ _ _ he1 he2 hi1 ho1 hi2 ho2 hs hr1 hr2
  rw [← he]
  exact (hA.union hB hAB).union hJ (Finset.disjoint_union_left.mpr ⟨hAJ, hBJ⟩)

def stageRegion {a : ℕ} (base : Finset (Site 2)) (input output : Boundary a)
    (extra : Finset (Site 3)) (start : ℤ) (H : ℕ) : Finset (Site 3) :=
  tailPrismCells start H base \ (extra ∪ (input.prefix start ∪ output.tail start H))

/-- Actual adjacent stages glue with their exact internal reserve set.
The final boundary height shift records its literal global cut level. -/
theorem append_boundary_stages_positive {P : Finset (Box 3)} {a : ℕ}
    (base : Finset (Site 2)) (input middle1 middle2 output : Boundary a)
    (extra1 extra2 : Finset (Site 3)) (start : ℤ) (H K : ℕ)
    (hi : input.Fits base H) (hm1 : middle1.Fits base H)
    (hm2 : middle2.Fits base K) (ho : output.Fits base K)
    (he1 : extra1 ⊆ tailPrismCells start H base)
    (he2 : extra2 ⊆ tailPrismCells (start + (H : ℤ)) K base)
    (hres1 : Disjoint (input.prefix start) (middle1.tail start H))
    (hres2 : Disjoint (middle2.prefix (start + (H : ℤ))) (output.tail (start + (H : ℤ)) K))
    (hstage1 : FiniteRegionTiling P (stageRegion base input middle1 extra1 start H))
    (hstage2 : FiniteRegionTiling P (stageRegion base middle2 output extra2 (start + (H : ℤ)) K))
    (hjoin : FiniteRegionTiling P (joinRegion middle1 middle2 start H \ (extra1 ∪ extra2))) :
    FiniteRegionTiling P (stageRegion base input (output.shiftHeight H) (extra1 ∪ extra2) start (H + K)) := by
  have h := compose_filled_regions (tailPrismCells start H base)
    (tailPrismCells (start + (H : ℤ)) K base) extra1 extra2
    (input.prefix start) (middle1.tail start H) (middle2.prefix (start + (H : ℤ)))
    (output.tail (start + (H : ℤ)) K) (tailPrismCells_append base start H K).1 he1 he2
    (Boundary.prefix_subset hi start) (Boundary.tail_subset hm1 start)
    (Boundary.prefix_subset hm2 _) (Boundary.tail_subset ho _)
    hres1 hres2 hstage1 hstage2 hjoin
  rw [(tailPrismCells_append base start H K).2] at h
  simpa only [stageRegion, Boundary.tail_shiftHeight] using h



end ContinuousRectangleTilings.ParticleBoundaryStages


