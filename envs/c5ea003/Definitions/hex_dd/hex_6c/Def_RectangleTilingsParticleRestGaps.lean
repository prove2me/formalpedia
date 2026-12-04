-- Prove2me | Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
-- name    : RectangleTilingsParticleRestGaps
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:57:32.499627+00:00
-- url     : https://prove2.me/theorems/dd6c4fe3-0a60-5e0b-9c96-d735efaa7cb4
-- title:
--   RectangleTilingsParticleRestGaps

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
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Literal positive composition across arbitrary resting gaps

The old tails extend through the entire resting gap. Their union with the
new prefixes is filled as one large periodic prism per occupied footprint.
Only the transverse exterior of the gap is filled separately. No relation
between the gap length and the particle type heights is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings.ParticleRestGaps

open SparseDetours ParticleBoundaryStages

def footprints {a : ℕ} (S : Boundary a) : Finset (Site 2) :=
  S.anchors.biUnion fun p => (square a p).finsetCells

theorem footprints_subset {a H : ℕ} {S : Boundary a} {base : Finset (Site 2)}
    (h : S.Fits base H) : footprints S ⊆ base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  exact (h p hp).2 hu

theorem fits_of_le {a H K : ℕ} {S : Boundary a} {base : Finset (Site 2)}
    (h : S.Fits base H) (hHK : H ≤ K) : S.Fits base K := by
  intro p hp
  exact ⟨(h p hp).1.trans hHK, (h p hp).2⟩





/-- Extending the old tails fills every occupied footprint throughout
the gap, even when that gap is shorter than any literal particle height. -/
theorem tail_extend_gap {a : ℕ} (S : Boundary a) (start : ℤ) (H G : ℕ)
    (hbefore : ∀ p ∈ S.anchors, S.height p ≤ H) :
    S.tail start (H + G) = S.tail start H ∪ tailPrismCells (start + (H : ℤ)) G (footprints S) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    have hut := (mem_tailPrismCells _ _ _ u).mp hu
    have hcast := Nat.cast_sub (R := ℤ) ((hbefore p hp).trans (Nat.le_add_right H G))
    have holdcast := Nat.cast_sub (R := ℤ) (hbefore p hp)
    by_cases ht : u 0 < start + (H : ℤ)
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p, hp,
        (mem_tailPrismCells _ _ _ u).mpr ⟨hut.1, by omega, hut.2.2⟩⟩
    · apply Finset.mem_union_right
      exact (mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by push_cast at hcast; omega,
        Finset.mem_biUnion.mpr ⟨p, hp, hut.2.2⟩⟩
  · intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      have hut := (mem_tailPrismCells _ _ _ u).mp hu
      have hcast := Nat.cast_sub (R := ℤ) ((hbefore p hp).trans (Nat.le_add_right H G))
      have holdcast := Nat.cast_sub (R := ℤ) (hbefore p hp)
      exact Finset.mem_biUnion.mpr ⟨p, hp,
        (mem_tailPrismCells _ _ _ u).mpr ⟨hut.1, by push_cast at hcast; omega, hut.2.2⟩⟩
    · have hut := (mem_tailPrismCells _ _ _ u).mp hu
      obtain ⟨p, hp, hfoot⟩ := Finset.mem_biUnion.mp hut.2.2
      have hcast := Nat.cast_sub (R := ℤ) ((hbefore p hp).trans (Nat.le_add_right H G))
      have hb : (S.height p : ℤ) ≤ H := by exact_mod_cast hbefore p hp
      exact Finset.mem_biUnion.mpr ⟨p, hp,
        (mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by push_cast at hcast; omega, hfoot⟩⟩

def spanningJoin {a : ℕ} (S T : Boundary a) (start : ℤ) (H G : ℕ) : Finset (Site 3) :=
  (S.tail start H ∪ tailPrismCells (start + (H : ℤ)) G (footprints S)) ∪
    T.prefix (start + ((H + G : ℕ) : ℤ))

theorem spanningJoin_eq_joinRegion {a : ℕ} (S T : Boundary a) (start : ℤ) (H G : ℕ)
    (hbefore : ∀ p ∈ S.anchors, S.height p ≤ H) :
    spanningJoin S T start H G = joinRegion S T start (H + G) := by
  rw [spanningJoin, ← tail_extend_gap S start H G hbefore]
  rfl

theorem exists_solid_periodic_prism_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (start : ℤ) (N : ℕ),
      (∀ i, (C : ℤ) ≤ base.upper i - base.lower i) → M ∣ N →
      FiniteRegionTiling P (tailPrismCells start N base.finsetCells) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  refine ⟨C, hC, fun M hM base start N hbase hN => ?_⟩
  have hh := hfill M hM base (∅ : Finset Unit) (fun _ => base) hbase
    (by simp) (by simp) (by simp) (by simp) (by simp) start N hN
  simpa only [Finset.biUnion_empty, Finset.sdiff_empty] using hh

/-- The occupied-column join across any periodic gap has a uniform
positive filling. Its one-prism length is H-before+G+after, with no
normal-height lower bound required. -/
theorem exists_positive_spanning_join_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (S T : Boundary a) (start : ℤ) (H G : ℕ),
      C ≤ a → (∀ p ∈ S.anchors, S.height p ≤ H) → M ∣ H → M ∣ G → PhaseMatched M S T →
      FiniteRegionTiling P (spanningJoin S T start H G) := by
  classical
  obtain ⟨C, _, hfill⟩ := exists_solid_periodic_prism_uniform_threshold hP
  refine ⟨C, fun M hM a S T start H G ha hbefore hH hG hphase => ?_⟩
  rw [spanningJoin_eq_joinRegion S T start H G hbefore]
  rw [joinRegion_eq_biUnion hphase]
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hu' : (fun j : Fin 2 => u j.succ) ∈ (square a p).finsetCells := by
      rcases Finset.mem_union.mp hu with hu | hu <;> exact ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    have hv' : (fun j : Fin 2 => u j.succ) ∈ (square a q).finsetCells := by
      rcases Finset.mem_union.mp hv with hv | hv <;> exact ((mem_tailPrismCells _ _ _ u).mp hv).2.2
    exact Finset.disjoint_left.mp (S.disjoint hp hq hpq) hu' hv'
  · intro p hp
    have hb := (hbefore p hp).trans (Nat.le_add_right H G)
    rw [(tailPrismCells_join (square a p).finsetCells start (H + G) (S.height p) (T.height p) hb).2]
    apply hfill M hM (square a p) (start + (S.height p : ℤ)) _
    · intro i
      change (C : ℤ) ≤ p i + (a : ℤ) - p i
      have hca : (C : ℤ) ≤ a := by exact_mod_cast ha
      omega
    · exact phaseCorrect_join_length_dvd M (H + G) (S.height p) (T.height p) hb (dvd_add hH hG) (hphase.2 p hp)

/-- The stationary separated footprint geometry needed only for filling
the gap's transverse exterior. It does not mention particle heights. -/
structure RestLayout {a : ℕ} (C : ℕ) (base : HalfOpenLatticeBox 2) (S : Boundary a) : Prop where
  baseThick : ∀ i, (C : ℤ) ≤ base.upper i - base.lower i
  nested : ∀ p ∈ S.anchors, (square a p).IsNestedIn base
  lowerGap : ∀ p ∈ S.anchors, ∀ i, p i = base.lower i ∨ (C : ℤ) ≤ p i - base.lower i
  upperGap : ∀ p ∈ S.anchors, ∀ i, p i + (a : ℤ) = base.upper i ∨
    (C : ℤ) ≤ base.upper i - (p i + (a : ℤ))
  separated : ∀ p ∈ S.anchors, ∀ q ∈ S.anchors, p ≠ q → (square a p).SeparatedBy (square a q) (6 * (C : ℤ))

theorem RestLayout.mono {a c C : ℕ} {base : HalfOpenLatticeBox 2} {S : Boundary a}
    (h : RestLayout C base S) (hc : c ≤ C) : RestLayout c base S := by
  have hc' : (c : ℤ) ≤ C := by exact_mod_cast hc
  refine ⟨fun i => hc'.trans (h.baseThick i), h.nested,
    fun p hp i => (h.lowerGap p hp i).imp id hc'.trans,
    fun p hp i => (h.upperGap p hp i).imp id hc'.trans, ?_⟩
  intro p hp q hq hpq
  obtain ⟨i, hi | hi⟩ := h.separated p hp q hq hpq
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

/-- The resting gap exterior fills at every period-divisible height,
including zero and heights shorter than the adjacent particle types. -/
theorem exists_gap_exterior_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : HalfOpenLatticeBox 2) (S : Boundary a) (start : ℤ) (G : ℕ),
      C ≤ a → RestLayout C base S → M ∣ G →
      FiniteRegionTiling P (tailPrismCells start G (base.finsetCells \ footprints S)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  refine ⟨C, hC, fun M hM a base S start G ha hgeo hG => ?_⟩
  apply hfill M hM base S.anchors (fun p => square a p) hgeo.baseThick hgeo.nested
  · intro p hp i
    change (C : ℤ) ≤ p i + (a : ℤ) - p i
    have hca : (C : ℤ) ≤ a := by exact_mod_cast ha
    omega
  · exact hgeo.lowerGap
  · exact hgeo.upperGap
  · exact hgeo.separated
  · exact hG

private theorem extension_proposition (s t e i o f : Prop)
    (he : e → s) (hi : i → s) (ho : o → s) (hf : f → t) (hs : s → ¬t) :
    ((s ∧ ¬(e ∨ (i ∨ o))) ∨ (t ∧ ¬f)) ↔
      (s ∨ t) ∧ ¬(e ∨ (i ∨ (o ∨ f))) := by
  tauto

private theorem extend_filled_region {P : Finset (Box 3)}
    (X Y E I O F : Finset (Site 3)) (hXY : Disjoint X Y)
    (hE : E ⊆ X) (hI : I ⊆ X) (hO : O ⊆ X) (hF : F ⊆ Y)
    (hA : FiniteRegionTiling P (X \ (E ∪ (I ∪ O)))) (hB : FiniteRegionTiling P (Y \ F)) :
    FiniteRegionTiling P ((X ∪ Y) \ (E ∪ (I ∪ (O ∪ F)))) := by
  classical
  have hd : Disjoint (X \ (E ∪ (I ∪ O))) (Y \ F) :=
    Finset.disjoint_left.mpr (fun _ hu hv =>
      Finset.disjoint_left.mp hXY (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1)
  have he : (X \ (E ∪ (I ∪ O))) ∪ (Y \ F) = (X ∪ Y) \ (E ∪ (I ∪ (O ∪ F))) := by
    ext u
    have he : u ∈ E → u ∈ X := fun hu => hE hu
    have hi : u ∈ I → u ∈ X := fun hu => hI hu
    have ho : u ∈ O → u ∈ X := fun hu => hO hu
    have hf : u ∈ F → u ∈ Y := fun hu => hF hu
    have hs : u ∈ X → u ∉ Y := fun hu hv => Finset.disjoint_left.mp hXY hu hv
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact extension_proposition _ _ _ _ _ _ he hi ho hf hs
  rw [← he]
  exact hA.union hB hd

theorem tailPrismCells_sdiff {n : ℕ} (start : ℤ) (H : ℕ) (base F : Finset (Site n)) :
    tailPrismCells start H (base \ F) = tailPrismCells start H base \ tailPrismCells start H F := by
  classical
  ext u
  simp only [Finset.mem_sdiff, mem_tailPrismCells]
  tauto

theorem tailPrismCells_height_mono {n H K : ℕ} (start : ℤ) (base : Finset (Site n)) (hHK : H ≤ K) :
    tailPrismCells start H base ⊆ tailPrismCells start K base := by
  intro u hu
  have hh : (H : ℤ) ≤ K := by exact_mod_cast hHK
  obtain ⟨hl, hu, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, by omega, hb⟩

/-- A previous filled stage and the gap exterior form a longer filled
stage with the old tails extended through the entire gap. -/
theorem extend_stage_through_gap_positive {P : Finset (Box 3)} {a : ℕ}
    (base : Finset (Site 2)) (input S : Boundary a) (extra : Finset (Site 3))
    (start : ℤ) (H G : ℕ) (hi : input.Fits base H) (hS : S.Fits base H)
    (he : extra ⊆ tailPrismCells start H base)
    (hstage : FiniteRegionTiling P (stageRegion base input S extra start H))
    (hgap : FiniteRegionTiling P (tailPrismCells (start + (H : ℤ)) G (base \ footprints S))) :
    FiniteRegionTiling P (stageRegion base input S extra start (H + G)) := by
  have hF : tailPrismCells (start + (H : ℤ)) G (footprints S) ⊆
      tailPrismCells (start + (H : ℤ)) G base := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, footprints_subset hS hb⟩
  rw [tailPrismCells_sdiff] at hgap
  have hh := extend_filled_region (tailPrismCells start H base)
    (tailPrismCells (start + (H : ℤ)) G base) extra (input.prefix start) (S.tail start H)
    (tailPrismCells (start + (H : ℤ)) G (footprints S)) (tailPrismCells_append base start H G).1
    he (Boundary.prefix_subset hi start) (Boundary.tail_subset hS start) hF hstage hgap
  rw [(tailPrismCells_append base start H G).2] at hh
  simpa only [stageRegion, tail_extend_gap S start H G (fun p hp => (hS p hp).1)] using hh

theorem input_disjoint_extended_tail {a : ℕ} (base : Finset (Site 2)) (input S : Boundary a)
    (start : ℤ) (H G : ℕ) (hi : input.Fits base H) (hS : S.Fits base H)
    (hres : Disjoint (input.prefix start) (S.tail start H)) :
    Disjoint (input.prefix start) (S.tail start (H + G)) := by
  rw [tail_extend_gap S start H G (fun p hp => (hS p hp).1)]
  apply Finset.disjoint_union_right.mpr
  refine ⟨hres, ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hleft := (mem_tailPrismCells _ _ _ u).mp (Boundary.prefix_subset hi start hu)
  have hright := (mem_tailPrismCells _ _ _ u).mp hv
  exact (not_lt_of_ge hright.1) hleft.2.1



end ContinuousRectangleTilings.ParticleRestGaps


