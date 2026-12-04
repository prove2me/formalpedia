-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.emitWithActualEndpointGrid
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:45:41.629103+00:00
-- url     : https://prove2.me/submissions/c69018f5-33ed-4399-a966-9b4a8bbd1e6c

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind





end ContinuousRectangleTilings

end

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)



theorem topFloor_bounds : E.emitterTop ≤ E.topFloor ∧ E.nativeTop ≤ E.topFloor ∧
    E.lookaheadTop ≤ E.topFloor ∧ E.attachedTop ≤ E.topFloor ∧ E.standaloneTop ≤ E.topFloor := by
  unfold topFloor
  omega





end ActualCapStartupScalars



namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)















end ActualCapLateScalars













end ContinuousRectangleTilings

end

/-! The counted upper cap and the fixed bank use the same three actual compartments. -/

set_option autoImplicit false
set_option maxHeartbeats 15400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical



namespace ScheduledMovieRealization.UpperCapLookahead

theorem actualMacroBank_guards
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
    {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    (machine : HalfOpenLatticeBox 3) {mesh : ℕ+} {phase : Site 3} {bankSide bankGap bankMargin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle machine) bankSide bankGap bankMargin)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hBudget : 6 * coarse + 1 + max (capWidth + 4 * coarse + W.expansion) lookReach ≤ bankGap) :
    (∀ j, machine.SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) ∧
    (∀ p ∈ Y.owners, ∀ j, (Y.chart.outer p).SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) := by
  let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
  have hG : 6 * (coarse : ℤ) + 1 + (grow : ℤ) ≤ bankGap := by exact_mod_cast hBudget
  have hBasic : 6 * (coarse : ℤ) + 1 ≤ bankGap := (le_add_of_nonneg_right (Int.natCast_nonneg grow)).trans hG
  have hUnit : (Sum.inr () : ι ⊕ Unit) ∈ bankObstacleKeys I :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ())
  refine ⟨fun j => (L.clears_obstacles ((), j) (Finset.mem_univ ()) (Sum.inr ()) hUnit).symm.lower_gap hBasic, ?_⟩
  intro p hp j
  have hOld (q : ι) (hq : q ∈ I) : (projectedLatticeBox (B q) movie).SeparatedBy (L.box ((), j)) (bankGap : ℤ) := by
    have hc := (L.clears_obstacles ((), j) (Finset.mem_univ ()) (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq)).symm
    have hq' := W.original_nested_physicalBox q (fun i => (hNest q hq i).2.1)
    exact hc.mono_endpoints (fun i => ⟨(hq' (movie.succAbove i)).1, (hq' (movie.succAbove i)).2.2⟩)
  have inherit (q : ι) (hq : q ∈ I) (hGrow : ∀ i,
      (projectedLatticeBox (B q) movie).lower i - (Y.chart.outer p).lower i ≤ (grow : ℤ) ∧
      (Y.chart.outer p).upper i - (projectedLatticeBox (B q) movie).upper i ≤ (grow : ℤ)) :
      (Y.chart.outer p).SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1) :=
    HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (F := L.box ((), j)) (budgetC := 0)
      (by simpa only [add_zero] using (hOld q hq).lower_gap hG) hGrow (fun i => by simp)
  cases p with
  | inl p =>
    have hp' : p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp hp
    have hq := ((mem_physicalCapInventory I A B movie true _).mp (W.upperCapOwners_mem p hp')).1
    apply inherit (Sum.elim id id p) hq
    intro i
    rw [Y.active_outer p]
    have h := X.growth p hp' i
    exact ⟨h.1.trans (Int.ofNat_le.mpr (le_max_left _ _)), h.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
  | inr p =>
    have hp' : p ∈ capLookaheadInventory I A B movie T.crossing true := Finset.inr_mem_disjSum.mp hp
    have hMem : p ∈ physicalMovieBandInventory I B movie T.crossing := by
      unfold capLookaheadInventory at hp'
      exact ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hp').1
    have hq := ((mem_physicalMovieBandInventory I B movie T.crossing p).mp hMem).1
    apply inherit p hq
    intro i
    rw [Y.lookahead_outer p]
    have h := (Y.extent p hp').growth i
    exact ⟨h.1.trans (Int.ofNat_le.mpr (le_max_right _ _)), h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

end ScheduledMovieRealization.UpperCapLookahead



end ContinuousRectangleTilings

end

/-! An emitting physical collar belongs to a bounded native owner.
The actual complete-run, lookahead, and bank enclosures are blank. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach)

theorem chart_actual_native_far {ζ : Type} (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
    (C : MixedCapCollars P M movie (projectedLatticeBox A movie) (Y.owners.disjSum bank)
      (Sum.elim Y.footprint blank) (A.upper movie - (top : ℤ)) top pad coarse radius space)
    {g0 B0 G far : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hRoom : ∀ j : Fin 3,
      (2 * (far : ℤ) + (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ)) ≤
        (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hOuter : ∀ p, C.outer (.inl p) = Y.chart.outer p)
    (hOld : ∀ q : ↥Y.owners,
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (Y.chart.collars q).count)
    (hBlank : ∀ q : ↥bank, (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) :
    ∀ (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count),
    let base := projectedLatticeBox A movie
    let j := (C.collars q).normal p
    (far : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
      (far : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j := by
  intro q p base j
  have hSmall : ∃ r ∈ I, (kind r).isBaseRun = false ∧
      C.outer q.val = X.chart.outer (.inl r) ∧ Sum.inl r ∈ W.upperCapOwners := by
    obtain ⟨q, hq⟩ := q
    rcases q with q | q
    · let old : ↥Y.owners := ⟨q, Finset.inl_mem_disjSum.mp hq⟩
      have hC : (C.collars ⟨.inl q, hq⟩).count = (Y.chart.collars old).count := hOld old
      rcases q with q | q
      · have hq' : q ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp old.property
        have hY := Y.active_count ⟨q, hq'⟩
        rcases q with r | r
        · obtain ⟨hCap, hNative⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq')
          have hi := ((mem_physicalCapInventory I A B movie true r).mp hCap).1
          exact ⟨r, hi, hNative, (hOuter (.inl (.inl r))).trans (Y.active_outer (.inl r)), hq'⟩
        · have hZero := hC.trans (hY.trans (X.run_blank r hq'))
          exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
      · have hp' := Finset.inr_mem_disjSum.mp old.property
        have hZero := hC.trans (Y.no_outlets q hp')
        exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
    · have hZero := hBlank ⟨q, Finset.inr_mem_disjSum.mp hq⟩
      exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
  obtain ⟨r, hr, hNative, hOuterEq, hrCap⟩ := hSmall
  have hw := (hGeom r hr).projected_width_bound hNative j
  have hg := X.growth (.inl r) hrCap j
  change (projectedLatticeBox (B r) movie).lower j - (X.chart.outer (Sum.inl r)).lower j ≤ _ ∧
    (X.chart.outer (Sum.inl r)).upper j - (projectedLatticeBox (B r) movie).upper j ≤ _ at hg
  have ho : (C.outer q.val).upper j - (C.outer q.val).lower j ≤
      (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) := by
    rw [hOuterEq]
    omega
  have hb := (C.collars q).normal_bounds p
  change ((C.collars q).box p).lower j =
      (annularGridInterval (C.outer q.val) ((Sum.elim Y.footprint blank) q.val) j (some ((C.collars q).side p))).1 ∧
    ((C.collars q).box p).upper j =
      (annularGridInterval (C.outer q.val) ((Sum.elim Y.footprint blank) q.val) j (some ((C.collars q).side p))).2 at hb
  have hInside := C.inner q.val q.property j
  have hSub : (C.outer q.val).lower j ≤ ((C.collars q).box p).lower j ∧
      ((C.collars q).box p).upper j ≤ (C.outer q.val).upper j := by
    cases h : (C.collars q).side p <;> simp only [h, annularGridInterval] at hb <;> omega
  have hRoom' := hRoom j
  change 2 * (far : ℤ) + (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
    base.upper j - base.lower j at hRoom'
  omega

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

/-! Emit the actual upper cap from its reserved chart, using native
owner readback to establish the late collector far margin. -/

set_option autoImplicit false
set_option maxHeartbeats 8600000
noncomputable section

namespace ContinuousRectangleTilings.ActualCapEmitterFarCompiler

open ProjectedArray
open scoped Classical

theorem emitActualProtected
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad capHeight : ℕ} {guard radius : ℤ}
    {scale capCount coarse arrayBound portBound arrayGap : ℕ} {space : ℤ} {far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space far roomFloor)
    {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
    {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
    (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
    (C : MixedCapCollars P M movie (projectedLatticeBox A movie) (Y.owners.disjSum bank)
      (Sum.elim Y.footprint blank) (A.upper movie - (top : ℤ)) top pad coarse radius space)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {minimum bound clearance : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) :
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ q : ↥Y.owners, (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (Y.chart.collars q).count) →
    (∀ q : ↥bank, (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin → far ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + (bound : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
      base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ 0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers → (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal) := by
  intro base tag n e row col hCount hSide hRoom hTop hRead hOuter hOld hBlank hGrid hFar hBase hSpan hNative hRoomClear
  exact emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    hCount hSide hRoom hTop hRead hOuter (fun q hq => (hOld q).trans hq) hBlank hGrid hBase (Or.inr hFar) hSpan
    (Y.chart_actual_native_far bank blank C hGeom hNative hOuter hOld hBlank) hRoomClear

end ContinuousRectangleTilings.ActualCapEmitterFarCompiler

end

/-! The preselected machine clears actual upper-cap collars by their proved raw growth. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach)

/-- Registering only the bounded transverse original projections is
enough at layout time. Later cap enclosures and lookahead guards stay
away by the source growth budget already provided by their constructors. -/
theorem sharedMachine_avoids_actual_outer
    {obs : κ → HalfOpenLatticeBox 3} {J : Finset κ}
    {events side width depth margin outerMargin reserveGap : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obs q = projectedLatticeBox (B p) movie)
    (hGuard : 6 * coarse + 1 + max (capWidth + 4 * coarse + W.expansion) lookReach ≤ reserveGap) :
    ∀ p ∈ Y.owners, G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1) := by
  let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
  have hG : 6 * (coarse : ℤ) + 1 + (grow : ℤ) ≤ reserveGap := by exact_mod_cast hGuard
  have hNone (j : Fin 3) : G.machine.lower j - G.machine.lower j ≤ (0 : ℤ) ∧
      G.machine.upper j - G.machine.upper j ≤ (0 : ℤ) := by simp
  intro p hp
  have hActual (r : ι) (hr : r ∈ I)
      (hGrow : ∀ j, (projectedLatticeBox (B r) movie).lower j - (Y.chart.outer p).lower j ≤ (grow : ℤ) ∧
        (Y.chart.outer p).upper j - (projectedLatticeBox (B r) movie).upper j ≤ (grow : ℤ)) :
      G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨q, hq, he⟩ := hOriginal r hr
    have h := (G.originalAvoid q hq).lower_gap hG
    rw [he] at h
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (by simpa only [add_zero] using h) hNone hGrow
  cases p with
  | inl p =>
    have hq : p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp hp
    have hr := (mem_physicalCapInventory I A B movie true _).mp (W.upperCapOwners_mem p hq)
    apply hActual (Sum.elim id id p) hr.1
    intro j
    rw [Y.active_outer p]
    have h := X.growth p hq j
    have hb : ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤ grow :=
      Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨h.1.trans hb, h.2.trans hb⟩
  | inr p =>
    have hq : p ∈ capLookaheadInventory I A B movie Rcap.crossing true := Finset.inr_mem_disjSum.mp hp
    have hm : p ∈ physicalMovieBandInventory I B movie Rcap.crossing := by
      unfold capLookaheadInventory at hq
      exact ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hq).1
    have hr : p ∈ I := ((mem_physicalMovieBandInventory I B movie Rcap.crossing p).mp hm).1
    apply hActual p hr
    intro j
    rw [Y.lookahead_outer p]
    have h := (Y.extent p hq).growth j
    have hb : (lookReach : ℤ) ≤ grow := Int.ofNat_le.mpr (le_max_right _ _)
    exact ⟨h.1.trans hb, h.2.trans hb⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

/-! Compile the actual cap in the common endpoint grid. Both cap branches
protect the fixed bank, and the attached branch protects the actual event's
inward compartments. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem emitWithActualEndpointGrid_p2mProof_52f286a0fe2b (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    (attached : Option (Fin events))
    {mesh : ℕ+} {phase : Site 3} {bankSide bankGap bankMargin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    {scale capCount arrayBound portBound far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
      scale capCount coarse arrayBound portBound U.arrayGap (U.space : ℤ) far roomFloor)
    (standalone : ActualCapStandaloneChartCompiler P M E.standaloneTop)
    (attach : ActualCapAttachedChartCompiler P M E.attachedTop)
    {minimum bound clearance : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obstacle q = projectedLatticeBox (B p) movie) :
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    let cutoff := max (max E.standaloneTop E.attachedTop) (max E.capPad coarse)
    let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
    2 * I.card + (3 + (M : ℕ)) ≤ capCount → E.topFloor ≤ top → 0 < coarse →
    0 < side → roomFloor ≤ side → cutoff ≤ side → (M : ℕ) ∣ side →
    U.eventMargin coarse ≤ margin → U.space ≤ U.eventPadding → (M : ℕ) ∣ U.eventPadding →
    4 * coarse ≤ outerMargin → far ≤ outerMargin →
    cutoff ≤ bankSide → 2 * U.space ≤ bankSide → (M : ℕ) ∣ bankSide →
    0 < bankMargin → 4 * coarse ≤ bankMargin →
    6 * coarse + 1 + grow ≤ bankGap → 6 * coarse + 1 + grow ≤ reserveGap →
    (∀ j, (cutoff : ℤ) ≤ base.upper j - base.lower j ∧ 2 * (U.space : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max E.capPad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + (bound : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
      base.upper j - base.lower j) →
    ∃ Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin U.arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ 0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
          (U.arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers → (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
        (U.space : ℤ)) ∧
      (∀ p j, (Z.ports.footprint p).SeparatedBy (L.box ((), j)) 0) ∧
      (∀ p event, attached = some event → ∀ residue,
        (Z.ports.footprint p).SeparatedBy (G.eventRoomEnvelope event true U.eventPadding residue) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal) := by
  intro base tag n e row col cutoff grow hCount hTop hCoarse hSide hRoom hCutSide hSideM hEventMargin hPadding hPaddingM
    hOuter hFar hCutBank hBankSpace hBankM hBankMargin hBankWall hBankGap hReserveGap hBase hSpan hNative
  obtain ⟨hEmitterTop, _, _, hAttachedTop, hStandaloneTop⟩ := E.topFloor_bounds
  obtain ⟨hMachineBank, hNativeBank⟩ := Y.actualMacroBank_guards G.machine L hNest hBankGap
  have hMachineNative := Y.sharedMachine_avoids_actual_outer G hOriginal hReserveGap
  have hBankGap' : 6 * coarse + 1 ≤ bankGap := by omega
  have hCoarseBase (j : Fin 3) : (coarse : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr ((le_max_right E.capPad coarse).trans (le_max_right _ _))).trans (hBase j).1
  have hZero : (0 : ℤ) ≤ U.space := Int.natCast_nonneg _
  have hNativeBank' (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) (j : Unit × Fin 3) :
      (Y.chart.outer p).SeparatedBy (L.box j) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨⟨⟩, j⟩ := j
    exact hNativeBank p hp j
  have hMachineBank' (j : Unit × Fin 3) : G.machine.SeparatedBy (L.box j) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨⟨⟩, j⟩ := j
    exact hMachineBank j
  cases attached with
  | none =>
    let bank := (Finset.univ : Finset Unit).product (Finset.univ : Finset (Fin 3))
    have hCut : max E.standaloneTop (max E.capPad coarse) ≤ cutoff :=
      max_le_max (le_max_left _ _) le_rfl
    obtain ⟨blank, C, hRead, hOld, hNew, hBlank, hOldCount, _⟩ := standalone Y.chart L
      (hStandaloneTop.trans hTop) hZero (hCut.trans hCutBank) (by exact_mod_cast hBankSpace)
      (fun j => ⟨(Int.ofNat_le.mpr hCut).trans (hBase j).1, (hBase j).2⟩) hBankM hBankMargin hBankWall hBankGap'
      (fun p hp j _ => hNativeBank' p hp j)
    have hCount' : 2 * I.card + bank.card ≤ capCount := by
      have hc : bank = Finset.univ := by
        ext p
        exact ⟨fun _ => Finset.mem_univ p, fun _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      rw [hc, Finset.card_univ]
      have hCard : Fintype.card (Unit × Fin 3) = 3 := by simp
      rw [hCard]
      omega
    have hRoomClear (q : ((ι ⊕ ι) ⊕ ι) ⊕ (Unit × Fin 3)) (hq : q ∈ Y.owners.disjSum bank) :
        (G.room tag).SeparatedBy (C.outer q) (6 * (coarse : ℤ) + 1) := by
      apply HalfOpenLatticeBox.SeparatedBy.subbox_left _ (G.roomNested tag)
      rcases q with q | q
      · rw [hOld]
        exact hMachineNative q (Finset.inl_mem_disjSum.mp hq)
      · rw [hNew]
        exact hMachineBank' q
    obtain ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, hSrcBank, hSrcFar⟩ :=
      emit.emitActualProtected W T X Y bank blank C G hGeom hCount' hSide hRoom (hEmitterTop.trans hTop)
        hRead hOld hOldCount (fun q => hBlank q.val q.property) hOuter hFar hCoarseBase hSpan hNative hRoomClear
    refine ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, ?_, ?_, hSrcFar⟩
    · intro p j
      rw [← hNew ((), j)]
      exact hSrcBank p ((), j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    · intro _ _ h
      cases h
  | some event =>
    let added := (Finset.univ : Finset (Unit × Fin 3)).disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    have hCut : max E.attachedTop (max E.capPad coarse) ≤ cutoff :=
      max_le_max (le_max_right _ _) le_rfl
    have hEventSpace : 2 * (U.space : ℤ) ≤ ((side + 2 * U.eventPadding : ℕ) : ℤ) := by
      exact_mod_cast (show 2 * U.space ≤ side + 2 * U.eventPadding by omega)
    obtain ⟨blank, C, hAdd, hRead, hOld, hNew, hBlank, hOldCount, hRoomClear⟩ :=
      attach Y.chart L G event true U.eventPadding tag (hAttachedTop.trans hTop) hZero hCoarse hEventMargin hOuter
        (by have h := hCut.trans hCutSide; omega) hEventSpace hSideM hPaddingM (hCut.trans hCutBank)
        (by exact_mod_cast hBankSpace) hBankM (fun j => ⟨(Int.ofNat_le.mpr hCut).trans (hBase j).1, (hBase j).2⟩)
        hBankMargin hBankWall hBankGap' hMachineNative hMachineBank' hNativeBank' (by simp [tag, upperCapEndpointTag])
    have hCount' : 2 * I.card + added.card ≤ capCount := hAdd.symm ▸ hCount
    obtain ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, hSrcBank, hSrcFar⟩ :=
      emit.emitActualProtected W T X Y added blank C G hGeom hCount' hSide hRoom (hEmitterTop.trans hTop)
        hRead hOld hOldCount hBlank hOuter hFar hCoarseBase hSpan hNative hRoomClear
    refine ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, ?_, ?_, hSrcFar⟩
    · intro p j
      have h := hSrcBank p (.inl ((), j)) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
      rw [hNew] at h
      exact h
    · intro p event' heq residue
      have h := hSrcBank p (.inr residue) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
      cases heq
      rw [hNew] at h
      exact h

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.emitWithActualEndpointGrid_p2mProof_52f286a0fe2b := @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.emitWithActualEndpointGrid_p2mProof_52f286a0fe2b
