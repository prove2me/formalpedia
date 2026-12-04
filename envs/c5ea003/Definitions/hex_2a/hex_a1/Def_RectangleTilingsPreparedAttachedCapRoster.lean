-- Prove2me | Definitions.hex_2a.hex_a1.Def_RectangleTilingsPreparedAttachedCapRoster
-- name    : RectangleTilingsPreparedAttachedCapRoster
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:41:12.343535+00:00
-- url     : https://prove2.me/theorems/2aa19352-6d46-5bc2-8dac-21decfff13b7
-- title:
--   RectangleTilingsPreparedAttachedCapRoster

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
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_65.hex_68.Def_RectangleTilingsActualPreparedCapRooms
import Definitions.hex_39.hex_e2.Def_RectangleTilingsPreparedCapCatalogue
import Definitions.hex_ac.hex_29.Def_RectangleTilingsPreparedNeutralCapPlan
import Definitions.hex_8f.hex_3e.Def_RectangleTilingsWideNativeCapStock
import Definitions.hex_32.hex_b4.Def_RectangleTilingsPreparedWideCapArrays
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_85.hex_83.Def_RectangleTilingsPreparedNeutralCapGeometry
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead

/-! The attached roof's roster is built from the actual cap inventory,
the three stationary bank compartments, the given neighboring event
rooms, and the literally placed cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000

noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization StationaryColumnCollar
open ProjectedRodExterior
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev AttachedCapLook (T : UpperCapRecodingWindow S) :=
  UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))

abbrev AttachedWideOwner (D : V.WideCapArrays) := (ι ⊕ Fin 3) ⊕ (Fin (M : ℕ) ⊕ Fin D.count)

def attachedWideKeys {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    Finset (V.AttachedWideOwner D) := (Y.wideNativeKeys.disjSum Finset.univ).disjSum (Finset.univ.disjSum Finset.univ)

def attachedWideBounds {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (clamp : Bool) :
    V.AttachedWideOwner D → HalfOpenLatticeBox 3
  | .inl (.inl p) => if clamp then Y.wideNativeInner L.wideCap.reach p else Y.wideNativeBase p
  | .inl (.inr n) => V.wideMacro n
  | .inr (.inl r) => V.wideEventEnvelope event r
  | .inr (.inr q) => arrayFootprint movie (D.atom q) U.scale

def attachedWideEmit {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    V.AttachedWideOwner D → Bool
  | .inl (.inl p) => Y.wideNativeEmits p
  | .inl (.inr _) | .inr (.inl _) => false
  | .inr (.inr _) => true

def attachedWideRemoved {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    V.AttachedWideOwner D → Finset (Site 3)
  | .inl (.inl p) => Y.wideNativeRemoved p
  | .inl (.inr _) | .inr (.inl _) => ∅
  | .inr (.inr q) => (arrayFootprint movie (D.atom q) U.scale).finsetCells





abbrev AttachedWideRoster {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :=
  SpacedPeriodicEnclosureRoster (V.attachedWideKeys Y D) (projectedLatticeBox A movie) (V.attachedWideBounds Y D event true)
    (capFixedEnds (projectedLatticeBox A movie)) M L.wideCap.collarMargin L.wideCap.spacing
    (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays)

















end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared


