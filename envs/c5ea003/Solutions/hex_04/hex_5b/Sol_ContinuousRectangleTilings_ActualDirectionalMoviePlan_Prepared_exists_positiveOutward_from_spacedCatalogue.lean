-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveOutward_from_spacedCatalogue
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:30:37.095859+00:00
-- url     : https://prove2.me/submissions/0287297f-5765-4676-85e6-34daeaccbb72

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_db.hex_4f.Def_RectangleTilingsSelectedCapArrayStock
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_2e.hex_8d.Def_RectangleTilingsPreparedPositiveOutwardCap
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry

/-! Select the actual cap atoms in the prescribed shared room before
choosing their outer lattice enclosures. The number and scale of the
literal arrays both precede the late outlet separation. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical








namespace SelectedCapArrayStock

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {scale height gap countBound : ℕ} {room : HalfOpenLatticeBox 3} {core : Finset (Site 3)}
  (X : SelectedCapArrayStock (P := P) M movie scale height gap countBound room core)

theorem placed (p : ArrayCarrier P) (hp : p ∈ X.boundary.carriers) :
    (arrayFootprint movie (X.boundary.atom p) scale).IsNestedIn room := by
  obtain ⟨q, he⟩ := X.exhaust p hp
  rw [he]
  intro j
  have hm := X.inset q j
  have hGap : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  exact ⟨by omega, arrayFootprint_ordered _ _ _ _, by omega⟩

theorem boundaryMargins (p : ArrayCarrier P) (hp : p ∈ X.boundary.carriers) (j : Fin 3) :
    room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (X.boundary.atom p) scale).lower j ∧
    (arrayFootprint movie (X.boundary.atom p) scale).upper j + (gap : ℤ) ≤ room.upper j := by
  obtain ⟨q, he⟩ := X.exhaust p hp
  exact he ▸ X.inset q j

theorem boundaryPair :
    (X.boundary.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (X.boundary.atom p) scale).SeparatedBy
        (arrayFootprint movie (X.boundary.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hne
  obtain ⟨a, ha⟩ := X.exhaust p hp
  obtain ⟨b, hb⟩ := X.exhaust q hq
  have hab : a.val ≠ b.val := by
    intro h
    have hAtoms := ha.trans ((congrArg X.atom (Fin.ext h)).trans hb.symm)
    exact hne (Prod.ext (congrArg Atom.tile hAtoms) (congrArg Atom.anchor hAtoms))
  rw [ha, hb]
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨0, Or.inl (X.ordered a b h 0)⟩
  · exact ⟨0, Or.inr (X.ordered b a h 0)⟩

end SelectedCapArrayStock

end ContinuousRectangleTilings.ProjectedArray

end

/-! Capacities precede the ordinary mesh. The late spatial budget uses
only fixed counts and widths from the common outside plan. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray














theorem CapWideLayout.choose_core_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    guard ≤ L.pairGap ∧ 1 + 8 * mesh ≤ L.pairGap ∧
      0 < L.coreWidth ∧ 1 ≤ L.stride ∧ L.coreWidth ≤ L.stride ∧
      (M : ℤ) ∣ (L.stride : ℤ) - 1 ∧
      L.stride * (capWideChartFat M capCount arrayCount + (M : ℕ)) = L.spacing ∧
      2 * L.reach + baseArrayGap ≤ L.arrayGap := by
  intro L
  let g := max (max guard (1 + 8 * mesh)) shoulderFloor
  let window := 2 * max cutoff g + 2 * cutoff + (M : ℕ) +
    endpointAvoidanceWidth portCount M (g + cutoff + (M : ℕ))
  let w := max far window
  have hw : w ≤ (M : ℕ) * w := Nat.le_mul_of_pos_left _ M.pos
  refine ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change 0 < w
    have hm := M.pos
    apply lt_of_lt_of_le _ (le_max_right far window)
    dsimp only [window]
    omega
  · exact Nat.le_add_right _ _
  · exact hw.trans (Nat.le_add_left _ _)
  · change (M : ℤ) ∣ ((1 + (M : ℕ) * w : ℕ) : ℤ) - 1
    push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · exact Nat.add_le_add_left (le_max_left _ _) _









end ContinuousRectangleTilings

end

/-! Identify the actual fixed stock protected by the spaced cap, and
reuse the exact cap-array inventory at the common endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 13000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

private theorem separated_stock_nested_right {A B X : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hX : X.IsNestedIn B) : A.SeparatedBy X gap := by
  obtain ⟨j, hj⟩ := h
  have hn := hX j
  exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
theorem exists_positiveOutward_from_spacedCatalogue_p2mProof_97f501eabec2 (T : UpperCapRecodingWindow S)
    (attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K)))
    (Y : UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
      (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)))
    {arrayCount : ℕ} {arrayDomain : Finset (Site 3)}
    (Uarr : SelectedCapArrayStock (P := P) M movie U.scale top L.wideCap.arrayGap arrayCount
      (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)) arrayDomain)
    {owner : Type} (keys : Finset owner) (stock : owner → HalfOpenLatticeBox 3)
    (C : SpacedPeriodicEnclosureRoster.PositiveCapCatalogue (P := P) (M := M) (B := projectedLatticeBox A movie)
      (I := keys) (X := stock) movie (A.upper movie - (top : ℤ)) top U.cap.aperture U.cap.capPad L.far
      L.wideCap.pairGap U.cap.capGuard (max L.cap.space L.lookReach) L.D.capPorts
      ((Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ Uarr.boundary.footprintSupport))
    (hArrayCount : arrayCount ≤ L.D.capArrays)
    (hArrayPhysical : Disjoint Uarr.boundary.footprintSupport (Y.owners.biUnion fun q => (Y.footprint q).finsetCells))
    (hActive : ∀ q ∈ W.upperCapOwners, ∃ t ∈ keys,
      (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie).IsNestedIn (stock t))
    (hNoOutlet : ∀ q : ↥Y.owners, (Y.chart.collars q).count = 0 → ∃ t ∈ keys, ∀ j,
      (stock t).lower j - (Y.chart.outer q.val).lower j ≤ (L.lookReach : ℤ) ∧
      (Y.chart.outer q.val).upper j - (stock t).upper j ≤ (L.lookReach : ℤ))
    (hHeld : ∀ q ∈ Uarr.boundary.carriers, ∃ t ∈ keys,
      (arrayFootprint movie (Uarr.boundary.atom q) U.scale).IsNestedIn (stock t))
    (hBank : ∀ j, ∃ t ∈ keys, (V.macroBank.box ((), j)).IsNestedIn (stock t))
    (hEvent : ∀ event, attached = some event → ∀ r, ∃ t ∈ keys,
      (V.grid.eventRoomEnvelope event true L.cap.eventPadding r).IsNestedIn (stock t)) :
    Nonempty (V.PositiveOutwardCap T attached) := by
  have hScalars := CapWideLayout.choose_core_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh
    L.cap.space L.far (2 * K + 3 + (M : ℕ)) L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space)
    (max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) L.lookReach)
  rw [← L.wideCap_eq] at hScalars
  have hGap : L.cap.arrayGap ≤ L.wideCap.arrayGap :=
    (le_max_left _ _).trans ((Nat.le_add_left _ _).trans hScalars.2.2.2.2.2.2.2)
  have hAtlas : 1 + 4 * L.ordinary.mesh ≤ L.cap.space :=
    (Nat.le_add_right _ _).trans L.cap_held_atlas_gap
  have hRoom : (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).IsNestedIn
      (projectedLatticeBox A movie) := fun j =>
    ⟨(V.grid.nested j).1.trans (V.grid.roomNested _ j).1, (V.grid.roomNested _ j).2.1,
      (V.grid.roomNested _ j).2.2.trans (V.grid.nested j).2.2⟩
  refine ⟨{
    look := Y
    array := Uarr.boundary
    channels := C.channels
    ports := C.ports
    positive := C.positive
    array_count := Uarr.arrayCount.trans hArrayCount
    array_height := Uarr.height_eq
    array_nested := Uarr.placed
    array_inset := ?_
    array_pair := ?_
    array_inside := Finset.biUnion_subset.mpr (fun p hp =>
      (Uarr.placed p hp).finsetCells_subset.trans hRoom.finsetCells_subset)
    physical_inside := Finset.biUnion_subset.mpr (fun p hp =>
      (Y.chart.inner p hp).finsetCells_subset.trans (Y.chart.nested p hp).finsetCells_subset)
    array_physical := hArrayPhysical
    port_width := C.widths
    port_pair := ?_
    active_clear := ?_
    no_outlet_clear := ?_
    transverse := C.transverse
    normal := C.normal
    helper := C.helper
    helper_clear := ?_
    source_held := ?_
    source_bank := ?_
    source_event := ?_
    source_inside := C.inside
    tile := C.tile }⟩
  · intro p hp j
    have h := Uarr.boundaryMargins p hp j
    have hg := Int.ofNat_le.mpr hGap
    change (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).lower j +
        (L.cap.arrayGap : ℤ) ≤ (arrayFootprint movie (Uarr.boundary.atom p) U.scale).lower j ∧
      (arrayFootprint movie (Uarr.boundary.atom p) U.scale).upper j + (L.cap.arrayGap : ℤ) ≤
        (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).upper j
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne
    exact (Uarr.boundaryPair hp hq hne).lower_gap (Int.ofNat_le.mpr hGap)
  · intro p q hne
    exact (C.pair hne).lower_gap (max_le
      (Int.ofNat_le.mpr hScalars.1) (by exact_mod_cast hScalars.2.1))
  · intro p q hq
    obtain ⟨t, ht, hNest⟩ := hActive q hq
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap
      (Int.ofNat_le.mpr (le_max_left _ _))

  · intro p q hq
    obtain ⟨t, ht, hGrow⟩ := hNoOutlet q hq
    obtain ⟨j, hj⟩ := C.clear_stock p t ht
    have hReach : (L.lookReach : ℤ) ≤ ((max L.cap.space L.lookReach : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (le_max_right _ _)
    have hm := hGrow j
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  · intro p
    have h := C.helper_clear p
    have hw : (1 : ℤ) + 8 * (L.ordinary.mesh : ℤ) ≤ L.wideCap.pairGap := by exact_mod_cast hScalars.2.1
    have hPos : (0 : ℤ) ≤ L.ordinary.mesh := Int.natCast_nonneg _
    exact ⟨by omega, by omega⟩
  · intro p q hq
    obtain ⟨t, ht, hNest⟩ := hHeld q hq
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap
      (Int.ofNat_le.mpr (le_max_left _ _))
  · intro p j
    obtain ⟨t, ht, hNest⟩ := hBank j
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap (by
      exact_mod_cast hAtlas.trans (le_max_left L.cap.space L.lookReach))
  · intro p event he r
    obtain ⟨t, ht, hNest⟩ := hEvent event he r
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap (Int.natCast_nonneg _)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveOutward_from_spacedCatalogue_p2mProof_97f501eabec2 := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveOutward_from_spacedCatalogue_p2mProof_97f501eabec2
