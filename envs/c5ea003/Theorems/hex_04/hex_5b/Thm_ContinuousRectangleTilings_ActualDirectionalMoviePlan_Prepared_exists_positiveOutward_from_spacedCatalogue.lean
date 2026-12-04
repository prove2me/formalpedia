-- Prove2me | Theorems.hex_04.hex_5b.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_positiveOutward_from_spacedCatalogue
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveOutward_from_spacedCatalogue
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:30:09.525513+00:00
-- url     : https://prove2.me/theorems/045b4b0b-c55d-5e0e-a8f6-3ba8418f4592
-- title:
--   Reading a positive outward cap from a spaced catalog
-- statement:
--   A completed positive cap catalog on the actual spaced stock, with the given tags for native owners, zero-outlet lookahead regions, arrays, bank boxes, and attached event rooms, determines the positive outward-cap certificate of the prepared movie. Its outlets satisfy the actual ownership, width, and separation constraints.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedSpacedCapReadback.lean, lines 34–140. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_2e.hex_8d.Def_RectangleTilingsPreparedPositiveOutwardCap
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Identify the actual fixed stock protected by the spaced cap, and
reuse the exact cap-array inventory at the common endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 13000
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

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

theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveOutward_from_spacedCatalogue (T : UpperCapRecodingWindow S)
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
    Nonempty (V.PositiveOutwardCap T attached) := by sorry
