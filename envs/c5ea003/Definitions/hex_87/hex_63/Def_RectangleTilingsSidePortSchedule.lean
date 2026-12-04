-- Prove2me | Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
-- name    : RectangleTilingsSidePortSchedule
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:36.857481+00:00
-- url     : https://prove2.me/theorems/876388f7-b3ae-5a1a-b549-abe73f949566
-- title:
--   RectangleTilingsSidePortSchedule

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_aa.hex_f1.Def_RectangleTilingsVariableSidePortEmission
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Finite side-port absorption schedule

The schedule clusters the original literal height intervals. A rounded
work envelope contains each positive absorption stage and reserves an
explicit amount of time afterward for dispersal or subsequent work.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages TypedParticle SparseDetours

def sidePortAbsorptionInterval (M : ℕ+) (padding : ℕ) (hull : EventInterval) : EventInterval :=
  eventWorkEnvelope M padding (fun _ => 0) M.pos hull

def sidePortWorkInterval (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ) (hull : EventInterval) : EventInterval :=
  eventWorkEnvelope M padding (fun D => work D + M) M.pos hull

def sidePortWorkBound (M : ℕ+) (initial padding : ℕ) (work : ℕ → ℕ) (N : ℕ) : ℕ :=
  eventClusterWorkBound initial padding M (fun D => work D + M) N



def absoluteSidePortHoles {ι : Type*} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (level : ι → ℤ) (depth : ι → ℕ) : Finset (Site 3) :=
  ports.biUnion fun p => tailPrismCells (level p) (depth p) (F p).finsetCells

/-- One extra period in the rounded work band leaves the entire
prescribed suffix after the exact absorption interval. -/
theorem sidePortAbsorptionInterval_reserved_work (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ)
    (hull : EventInterval) :
    let S := sidePortAbsorptionInterval M padding hull
    let E := sidePortWorkInterval M padding work hull
    S.lower = E.lower ∧ S.upper + (work hull.width : ℤ) ≤ E.upper := by
  let S := sidePortAbsorptionInterval M padding hull
  let E := sidePortWorkInterval M padding work hull
  have hS := (roundUpMultiple_spec M.pos (hull.upper + (padding : ℤ))).2.2
  have hE := (eventWorkEnvelope_pad (M : ℕ) padding (fun D => work D + M) M.pos hull).2
  change hull.upper + ((work hull.width + (M : ℕ) : ℕ) : ℤ) + (padding : ℤ) ≤ E.upper at hE
  have hS' : S.upper < hull.upper + (padding : ℤ) + (M : ℕ) := by
    unfold S sidePortAbsorptionInterval eventWorkEnvelope
    dsimp only
    simpa only [Nat.cast_zero, add_zero] using hS
  push_cast at hE
  change S.lower = E.lower ∧ S.upper + (work hull.width : ℤ) ≤ E.upper
  exact ⟨rfl, by omega⟩

theorem sidePortAbsorptionInterval_spec {ι : Type*} (M : ℕ+) (padding : ℕ) (ports : Finset ι)
    (level : ι → ℤ) (depth : ι → ℕ) :
    let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) ports
    let S := sidePortAbsorptionInterval M padding hull
    (M : ℤ) ∣ S.lower ∧ (M : ℕ) ∣ S.width ∧
      S.width ≤ hull.width + 2 * padding + 2 * M ∧
      ∃ front : ι → ℕ, ∀ p ∈ ports, S.lower + (front p : ℤ) = level p ∧
        padding ≤ front p ∧ front p + depth p + padding ≤ S.width := by
  let source (p : ι) := sidePortEvent (level p) (depth p)
  let hull := eventPhysicalHull source ports
  let S := sidePortAbsorptionInterval M padding hull
  obtain ⟨hl, hu⟩ := eventWorkEnvelope_dvd (M : ℕ) padding (fun _ => 0) M.pos hull
  have hw : (M : ℕ) ∣ S.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [S.width_cast]
    exact dvd_sub hu hl
  have hSize : S.width ≤ hull.width + 2 * padding + 2 * M := by
    simpa only [Nat.add_zero] using eventWorkEnvelope_width_le (M : ℕ) padding (fun _ => 0) M.pos hull
  let front (p : ι) := (level p - S.lower).toNat
  refine ⟨hl, hw, hSize, front, ?_⟩
  intro p hp
  have hPad := eventWorkEnvelope_member_padding source hp M padding (fun _ => 0) M.pos
  change S.lower + (padding : ℤ) ≤ level p ∧ level p + (depth p : ℤ) + (padding : ℤ) ≤ S.upper at hPad
  obtain ⟨hleft, hright⟩ := hPad
  have hPadNonneg : (0 : ℤ) ≤ padding := Int.natCast_nonneg _
  have hFront : (front p : ℤ) = level p - S.lower := Int.toNat_of_nonneg (by omega)
  have hWidth := S.width_cast
  change S.lower + (front p : ℤ) = level p ∧
    padding ≤ front p ∧ front p + depth p + padding ≤ S.width
  refine ⟨by omega, Int.ofNat_le.mp (by omega), Int.ofNat_le.mp ?_⟩
  push_cast
  omega

/-- The geometric work schedule is independent of the source clearance
parameter. Endpoint buffers use the resulting uniform work bound. -/
theorem exists_sidePortWorkSchedule {ι : Type*} [DecidableEq ι] (M : ℕ+)
    (initial padding : ℕ) (work : ℕ → ℕ) (hWork : Monotone work)
    (events : Finset ι) (level : ι → ℤ) (depth : ι → ℕ) (ambient : EventInterval)
    (hDepth : ∀ p ∈ events, depth p ≤ initial)
    (hMargin : ∀ p ∈ events,
      ambient.lower + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ level p ∧
        level p + (depth p : ℤ) + (sidePortWorkBound M initial padding work events.card : ℤ) ≤ ambient.upper) :
    let hull := fun C => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) C
    let env := fun C => sidePortWorkInterval M padding work (hull C)
    ∃ clusters : Finset (Finset ι),
      IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
      (∀ C ∈ clusters, (hull C).width ≤ eventClusterHullBound initial padding M
        (fun D => work D + M) events.card) ∧
      (∀ C ∈ clusters, (env C).width ≤ sidePortWorkBound M initial padding work events.card ∧
        (env C).IsInside ambient) ∧
      ∀ A ∈ clusters, ∀ B ∈ clusters, A ≠ B → (env A).Separated (env B) := by
  let source (p : ι) := sidePortEvent (level p) (depth p)
  let hull (C : Finset ι) := eventPhysicalHull source C
  let env (C : Finset ι) := sidePortWorkInterval M padding work (hull C)
  let reserve (D : ℕ) := work D + (M : ℕ)
  have hMono : Monotone reserve := fun _ _ h => Nat.add_le_add_right (hWork h) _
  have hInitial (p : ι) (hp : p ∈ events) : (source p).width ≤ initial := by
    apply Int.ofNat_le.mp
    rw [EventInterval.width_cast]
    change level p + (depth p : ℤ) - level p ≤ (initial : ℤ)
    rw [add_sub_cancel_left]
    exact Int.ofNat_le.mpr (hDepth p hp)
  obtain ⟨clusters, hPart, hCard, hHull, hWidth, hSep⟩ :=
    exists_separated_eventWorkEnvelopes events source initial padding M reserve hMono M.pos hInitial
  refine ⟨clusters, hPart, hCard, ?_, ?_, hSep⟩
  · intro C hC
    exact (hHull C hC).trans
      (eventClusterHullBound_mono initial padding M reserve (Finset.card_le_card (hPart.members_subset hC)))
  · intro C hC
    have hW : (env C).width ≤ sidePortWorkBound M initial padding work events.card := hWidth C hC
    obtain ⟨p, hp⟩ := hPart.nonempty C hC
    have hP : (source p).IsInside (env C) :=
      (inside_eventPhysicalHull source hp).trans (inside_eventWorkEnvelope M padding reserve M.pos (hull C))
    exact ⟨hW, hP.container_inside_of_ambient_buffer _ hW (hMargin p (hPart.members_subset hC hp))⟩

theorem IsEventPartition.absoluteSidePortHoles {ι : Type*} [DecidableEq ι]
    {events : Finset ι} {clusters : Finset (Finset ι)} (h : IsEventPartition events clusters)
    (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ) :
    clusters.biUnion (fun C => absoluteSidePortHoles C F level depth) =
      absoluteSidePortHoles events F level depth := by
  ext u
  simp only [ContinuousRectangleTilings.absoluteSidePortHoles, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, p, hp, hu⟩
    exact ⟨p, h.members_subset hC hp, hu⟩
  · rintro ⟨p, hp, hu⟩
    obtain ⟨C, hC, hp⟩ := Finset.mem_biUnion.mp (h.cover.symm ▸ hp)
    exact ⟨C, hC, p, hp, hu⟩

/-- Order the disjoint work bands for a bottom-to-top stage chain. -/
theorem EventInterval.exists_chronological_list {α : Type*} [DecidableEq α]
    (blocks : Finset α) (band : α → EventInterval)
    (hSep : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → (band A).Separated (band B)) :
    ∃ ordered : List α, ordered.Nodup ∧ ordered.toFinset = blocks ∧
      ordered.Pairwise (fun A B => (band A).upper < (band B).lower) := by
  let r (A B : α) := (band A).lower ≤ (band B).lower
  letI : DecidableRel r := fun A B => Int.decLe (band A).lower (band B).lower
  letI : Std.Total r := ⟨fun A B => le_total (band A).lower (band B).lower⟩
  letI : IsTrans α r := ⟨fun _ _ _ h k => le_trans h k⟩
  let ordered := blocks.toList.mergeSort (fun A B => decide (r A B))
  have hPerm : ordered.Perm blocks.toList := List.mergeSort_perm _ _
  have hN : ordered.Nodup := hPerm.nodup_iff.mpr blocks.nodup_toList
  have hMem (A : α) : A ∈ ordered ↔ A ∈ blocks := by
    rw [hPerm.mem_iff, Finset.mem_toList]
  have hLower : ordered.Pairwise r := List.pairwise_mergeSort' r _
  refine ⟨ordered, hN, ?_, List.pairwise_iff_getElem.mpr ?_⟩
  · ext A
    exact List.mem_toFinset.trans (hMem A)
  · intro i j hi hj hlt
    have hneq : ordered[i] ≠ ordered[j] := fun he => (Nat.ne_of_lt hlt) (hN.getElem_inj_iff.mp he)
    have hse := hSep ordered[i] ((hMem _).mp (List.getElem_mem hi))
      ordered[j] ((hMem _).mp (List.getElem_mem hj)) hneq
    have hl : (band ordered[i]).lower ≤ (band ordered[j]).lower :=
      List.pairwise_iff_getElem.mp hLower i j hi hj hlt
    exact hse.resolve_right (not_lt_of_ge (hl.trans (band ordered[j]).ordered))



end ContinuousRectangleTilings


