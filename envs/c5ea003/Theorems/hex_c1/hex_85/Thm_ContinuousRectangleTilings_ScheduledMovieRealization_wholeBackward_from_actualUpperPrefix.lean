-- Prove2me | Theorems.hex_c1.hex_85.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_wholeBackward_from_actualUpperPrefix
-- name    : ContinuousRectangleTilings.ScheduledMovieRealization.wholeBackward_from_actualUpperPrefix
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:44:45.741582+00:00
-- url     : https://prove2.me/theorems/c1854508-9316-5c2d-baab-a287e0e2500f
-- title:
--   Joining a positive upper prefix to the backward chronology
-- statement:
--   Given a positive upper prefix whose input array matches the initial backward state, positive cells for the remaining backward chronology, and the stated collector retimings, there is a single positive right outside stage. Its input array phase matches the waiting dual of the final chronological state.
-- source:
--   Lean project Theorems/RectangleTilingsActualCausalBackwardBootstrap.lean, lines 25–104. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling (lines 194–204).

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
import Mathlib.Data.Finset.Sort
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_38.hex_7d.Def_RectangleTilingsCausalOutsideCollectorRetiming
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual upper prefix, with its stable earlier parked lanes, joins
the inward causal suffix. Its exact reflected world is the center-facing
right source family, after retiming the suffix to the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

section
namespace ContinuousRectangleTilings.ScheduledMovieRealization
end ContinuousRectangleTilings.ScheduledMovieRealization
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem ContinuousRectangleTilings.ScheduledMovieRealization.wholeBackward_from_actualUpperPrefix {scale : ℕ} {start seam : ℤ}
    (C : LiteralMovieChronology start (-S.outsideStart) M) (hSeam : start = -seam)
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie (projectedLatticeBox A movie).finsetCells k)
    (state : ℕ → ArrayBoundary P movie scale)
    {α : Type} (E : Finset α) (capX capY : α → StraightMovieBridge M movie)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (capInput : ArrayBoundary P movie scale) (capHeight : ℕ)
    (hPhase : capInput.PhaseMatched M ((state 0).waitingDual M))
    (hCapEnd : seam + (capHeight : ℤ) = A.upper movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := E.biUnion fun p => (capX p).cells ∪ (capY p).cells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let rightKeys := E.disjSum (Finset.univ : Finset (Key D))
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let streams := rightKeys.biUnion fun p => (XR p).cells ∪ (YR p).cells
    (∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1))) →
    PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ reflectRegion movie 0 capWorld) ∩ extrudedRegion movie seam capHeight base)
      seam capHeight →
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M ((state C.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ streams) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
        S.outsideStart S.rightHeight := by sorry
