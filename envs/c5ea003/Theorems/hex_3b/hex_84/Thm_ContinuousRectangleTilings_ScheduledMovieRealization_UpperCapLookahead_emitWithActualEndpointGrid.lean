-- Prove2me | Theorems.hex_3b.hex_84.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapLookahead_emitWithActualEndpointGrid
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.emitWithActualEndpointGrid
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:45:02.491267+00:00
-- url     : https://prove2.me/theorems/3b8472e3-be57-555b-8fcd-3618cf28ab95
-- title:
--   Upper cap emission on the actual endpoint grid
-- statement:
--   Under the stated count, width and spacing budgets, the exact endpoint grid and three bank compartments support an upper cap with a nonempty literal port family. The array footprints lie in the designated cap room, and the ports avoid each array footprint, the macro bank and any attached event envelope with the prescribed margins.
-- source:
--   Lean project Theorems/RectangleTilingsActualCapRoomEmission.lean, lines 26–155. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_ba.hex_f3.Def_RectangleTilingsActualGuardedCapBank
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the actual cap in the common endpoint grid. Both cap branches
protect the fixed bank, and the attached branch protects the actual event's
inward compartments. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

section
namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.emitWithActualEndpointGrid (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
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
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal) := by sorry
