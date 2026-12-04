-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:12:32.3932+00:00
-- url     : https://prove2.me/submissions/83925e55-9ba5-4e46-963c-da5db8e3e4c5

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_4d.hex_f5.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_separated_periodicRunCapCollars_four
import Theorems.hex_62.hex_d2.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positive_parkedLaneCollars_four

/-! Actual late-clearance waiting lane enclosures and positive restoration. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- A raw parked clip only needs its original periodic normal side.
The construction produces actual late-clearance outer enclosures,
automatically retaining a `6*C+1` mutual gap. Positive shell tilings
restore the literal original clip union for every periodic waiting slab. -/
theorem TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four_p2mProof_0d8ea6d9b94c {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C bound : ℕ, 0 < C → 0 < bound →
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (raw : ι → PeriodicMovieClip M movie),
    let pad := waitingLanePad M cutoff C
    let reach := waitingLaneReach M cutoff C bound
    (∀ j, ((bound + 2 * cutoff + (M : ℕ) + 2 * (pad + 4 * C) + 1 : ℕ) : ℤ) ≤
      B.upper j - B.lower j) →
    (∀ p ∈ I, (raw p).footprint.IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).footprint.upper j - (raw p).footprint.lower j) →
    (∀ p ∈ I, ∀ j ≠ (raw p).normal,
      (raw p).footprint.upper j - (raw p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, ∀ j,
      let need : ℕ := if j = (raw p).normal then cutoff else cutoff + (M : ℕ) + pad + 4 * C
      ((raw p).footprint.lower j = B.lower j ∨ (need : ℤ) ≤ (raw p).footprint.lower j - B.lower j) ∧
      ((raw p).footprint.upper j = B.upper j ∨ (need : ℤ) ≤ B.upper j - (raw p).footprint.upper j)) →
    ((I : Set ι).Pairwise fun p q => (raw p).footprint.SeparatedBy (raw q).footprint
      (((6 * C + 1 + 2 * reach : ℕ) : ℤ))) →
    ∃ outer : ι → PeriodicMovieClip M movie,
      (∀ p ∈ I, (raw p).footprint.IsNestedIn (outer p).footprint ∧ (outer p).footprint.IsNestedIn B) ∧
      (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (outer p).footprint.upper j - (outer p).footprint.lower j) ∧
      (∀ p ∈ I, ∀ j,
        ((outer p).footprint.lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (outer p).footprint.lower j - B.lower j) ∧
        ((outer p).footprint.upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (outer p).footprint.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo B (outer p).footprint) ∧
      ((I : Set ι).Pairwise fun p q =>
        (outer p).footprint.SeparatedBy (outer q).footprint (6 * (C : ℤ) + 1)) ∧
      (∀ p ∈ I, ∀ j,
        (raw p).footprint.lower j - (outer p).footprint.lower j ≤ (reach : ℤ) ∧
        (outer p).footprint.upper j - (raw p).footprint.upper j ≤ (reach : ℤ)) ∧
      (∀ p ∈ I, (outer p).start = (raw p).start ∧ (outer p).width = (raw p).width) ∧
      (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
        FiniteRegionTiling P (extrudedRegion movie start height
          (I.biUnion fun p => (outer p).footprint.finsetCells \ (raw p).footprint.finsetCells))) := by
  classical
  obtain ⟨firstCutoff, first⟩ := hP.exists_positive_parkedLaneCollars_four M hM movie
  obtain ⟨secondCutoff, second⟩ := hP.exists_separated_periodicRunCapCollars_four M hM movie
  let cutoff := max firstCutoff secondCutoff + 1
  have hc0 : firstCutoff ≤ cutoff := by dsimp only [cutoff]; omega
  have hc1 : secondCutoff ≤ cutoff := by dsimp only [cutoff]; omega
  refine ⟨cutoff, by dsimp only [cutoff]; omega, ?_⟩
  intro C bound hC hBound ι I B raw pad reach hRoom hNest hMin hBoundRaw hWall hPair
  let initialReach := bound + 2 * cutoff + (M : ℕ)
  have hPadLower : cutoff + C + 1 ≤ pad := by
    change cutoff + C + 1 ≤ (M : ℕ) * (cutoff + C + 1)
    have hp := M.pos
    nlinarith
  have hPad : secondCutoff ≤ pad := hc1.trans (by omega)
  have hPadC : C ≤ pad := by omega
  have hPadPeriod : (M : ℕ) ∣ pad := ⟨cutoff + C + 1, rfl⟩
  have hGapIndex : 6 * C + 1 + 2 * (pad + 4 * C) + 2 * (bound + 2 * cutoff + (M : ℕ)) =
      6 * C + 1 + 2 * reach := by
    dsimp only [reach, waitingLaneReach, pad]
    omega
  obtain ⟨R, hRNest, hNormal, hRPeriod, hRBound, hRGrow, hRWall, hRPair, hRShell⟩ :=
    first I B raw cutoff (pad + 4 * C) bound (6 * C + 1 + 2 * (pad + 4 * C))
      hc0 hBound hNest
      (fun p hp j => (Int.ofNat_le.mpr hc0).trans (hMin p hp j)) hBoundRaw
      (fun p hp j hj => by have h := hRoom j; push_cast at h; omega)
      (fun p hp j hj => by simpa only [if_neg hj, Nat.cast_add, add_assoc] using hWall p hp j)
      (by rw [hGapIndex]; exact hPair)
  have hRMin (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (secondCutoff : ℤ) ≤ (R p).upper j - (R p).lower j := by
    have hn := (hRNest p hp).1 j
    have hm := hMin p hp j
    have hc : (secondCutoff : ℤ) ≤ cutoff := Int.ofNat_le.mpr hc1
    omega
  have hRFace (p : ι) (hp : p ∈ I) (j : Fin 3) :
      let need : ℤ := ((if j = (raw p).normal then secondCutoff else pad + 4 * C : ℕ) : ℤ)
      ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
      ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j) := by
    by_cases hj : j = (raw p).normal
    · subst j
      have hl := (hNormal p hp).1
      have hu := (hNormal p hp).2
      simp only [if_true, hl, hu]
      have hw := hWall p hp (raw p).normal
      simp only [if_true] at hw
      exact hw.imp
        (fun h => h.imp id (fun h => (Int.ofNat_le.mpr hc1).trans h))
        (fun h => h.imp id (fun h => (Int.ofNat_le.mpr hc1).trans h))
    · simpa only [if_neg hj] using hRWall p hp j hj
  obtain ⟨E, hENest, hEWidth, hEPeriod, hEWall, hEGrow, hENonspan, hEPair,
      hEProtect, hEShell, _⟩ := second I B R (fun p => (raw p).normal) pad (4 * C)
        initialReach hPad hPadPeriod hRoom (fun p hp => (hRNest p hp).2)
        hRMin hRBound hRPeriod hRFace (by
          intro p hp q hq hpq
          obtain ⟨j, hs | hs⟩ := hRPair hp hq hpq
          · exact ⟨j, Or.inl (by push_cast at hs ⊢; omega)⟩
          · exact ⟨j, Or.inr (by push_cast at hs ⊢; omega)⟩)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (raw p).footprint.lower j - (E p).lower j ≤ (reach : ℤ) ∧
        (E p).upper j - (raw p).footprint.upper j ≤ (reach : ℤ) := by
    have h0 := hRGrow p hp j
    have h1 := hEGrow p hp j
    dsimp only [reach, waitingLaneReach]
    push_cast at h0 h1 ⊢
    omega
  have hFinalPair : (I : Set ι).Pairwise fun p q =>
      (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1) := by
    intro p hp q hq hpq
    have h := hPair hp hq hpq
    have he : (((6 * C + 1 + 2 * reach : ℕ) : ℤ)) =
        (6 * (C : ℤ) + 1) + (reach : ℤ) + (reach : ℤ) := by push_cast; ring
    rw [he] at h
    exact h.expanded_both (hGrowth p hp) (hGrowth q hq)
  let outer (p : ι) : PeriodicMovieClip M movie := if hp : p ∈ I then
    { footprint := E p
      normal := (raw p).normal.succAbove (0 : Fin 2)
      ordered := fun j => ((hENest p hp).1 j).1.trans
        (((hRNest p hp).1 j).1.trans (((raw p).ordered j).trans
          (((hRNest p hp).1 j).2.2.trans ((hENest p hp).1 j).2.2)))
      periodic := hEPeriod p hp _ (Fin.succAbove_ne _ _)
      start := (raw p).start
      width := (raw p).width }
    else raw p
  have ho (p : ι) (hp : p ∈ I) : (outer p).footprint = E p := by simp only [outer, dif_pos hp]
  refine ⟨outer, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [ho p hp]
    refine ⟨fun j => ?_, (hENest p hp).2⟩
    have h0 := (hRNest p hp).1 j
    have h1 := (hENest p hp).1 j
    exact ⟨h1.1.trans h0.1, h0.2.1, h0.2.2.trans h1.2.2⟩
  · intro p hp j
    rw [ho p hp]
    exact (Int.ofNat_le.mpr hPadC).trans (hEWidth p hp j)
  · intro p hp j
    rw [ho p hp]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hEWall p hp j
  · intro p hp
    rw [ho p hp]
    exact hENonspan p hp
  · intro p hp q hq hpq
    rw [ho p hp, ho q hq]
    exact hFinalPair hp hq hpq
  · intro p hp j
    rw [ho p hp]
    exact hGrowth p hp j
  · intro p hp
    simp [outer, hp]
  · intro start height hPeriod
    let outside := I.biUnion fun p => (E p).finsetCells \ (R p).finsetCells
    let inside := I.biUnion fun p => (R p).finsetCells \ (raw p).footprint.finsetCells
    have hOutside : FiniteRegionTiling P (extrudedRegion movie start height outside) := by
      rw [extrudedRegion_biUnion]
      apply FiniteRegionTiling.biUnion
      · intro p hp q hq hpq
        exact extrudedRegion_disjoint movie start height
          (((hFinalPair hp hq hpq).disjoint_finsetCells (by omega)).mono
            Finset.sdiff_subset Finset.sdiff_subset)
      · intro p hp
        exact hEShell p hp start height hPeriod
    have hInside := hRShell start height hPeriod
    have hDis : Disjoint outside inside := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hxE, hxR⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyR, _⟩ := Finset.mem_sdiff.mp hy
      by_cases he : p = q
      · subst q
        exact hxR hyR
      · exact Finset.disjoint_left.mp ((hFinalPair hp hq he).disjoint_finsetCells (by omega)) hxE
          ((hENest q hq).1.finsetCells_subset hyR)
    have hRegion : outside ∪ inside =
        I.biUnion (fun p => (outer p).footprint.finsetCells \ (raw p).footprint.finsetCells) := by
      ext x
      simp only [outside, inside, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro (⟨p, hp, hxE, hxR⟩ | ⟨p, hp, hxR, hxRaw⟩)
        · refine ⟨p, hp, by simpa only [ho p hp] using hxE, ?_⟩
          exact fun hx => hxR ((hRNest p hp).1.finsetCells_subset hx)
        · exact ⟨p, hp, by simpa only [ho p hp] using ((hENest p hp).1.finsetCells_subset hxR), hxRaw⟩
      · rintro ⟨p, hp, hxE, hxRaw⟩
        rw [ho p hp] at hxE
        by_cases hxR : x ∈ (R p).finsetCells
        · exact Or.inr ⟨p, hp, hxR, hxRaw⟩
        · exact Or.inl ⟨p, hp, hxE, hxR⟩
    have hExtrude : extrudedRegion movie start height outside ∪ extrudedRegion movie start height inside =
        extrudedRegion movie start height
          (I.biUnion fun p => (outer p).footprint.finsetCells \ (raw p).footprint.finsetCells) := by
      rw [← hRegion]
      ext x
      simp only [mem_extrudedRegion, Finset.mem_union]
      tauto
    exact hExtrude ▸ hOutside.union hInside (extrudedRegion_disjoint movie start height hDis)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four_p2mProof_0d8ea6d9b94c := @ContinuousRectangleTilings.TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four_p2mProof_0d8ea6d9b94c
