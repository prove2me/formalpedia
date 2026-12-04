-- Prove2me | Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
-- name    : RectangleTilingsDirectionalFillerFromRealizedMovie
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:53.311635+00:00
-- url     : https://prove2.me/theorems/4cc4125b-f6f9-564b-8974-78159e44616b
-- title:
--   RectangleTilingsDirectionalFillerFromRealizedMovie

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_4a.hex_15.Def_RectangleTilingsActualNumericalAssembly
import Definitions.hex_9e.hex_8b.Def_RectangleTilingsNonspanningRunSourcePorts
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_41.hex_a5.Def_RectangleTilingsNonspanningRunAllocation
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Separate the early directional minimum, the bounded source catalogue,
and the late geometry of the actual punctured box. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure MovieEarlyFloors where
  event : ℕ
  bottom : ℕ
  top : ℕ
  physical : ℕ
  parking : ℕ

structure MovieEarlySizes (M : ℕ+) (floor : MovieEarlyFloors) where
  minimum : ℕ
  padding : ℕ
  oldSide : ℕ
  oldCount : ℕ
  runSide : ℕ
  runCount : ℕ
  slot : ℕ
  minimum_pos : 0 < minimum
  physical_le : floor.physical ≤ minimum
  bottom_lt : floor.bottom < minimum
  top_le : floor.top + (M : ℕ) ≤ minimum
  event_le : floor.event ≤ padding
  runSide_pos : 0 < runSide
  slot_pos : 0 < slot
  parking_le : floor.parking ≤ slot
  slot_period : (M : ℕ) ∣ slot

structure RealizedMovieSizing {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) where
  basePadding : ℕ
  length : ℕ
  collectorGap : ℕ
  ordinaryCap : ℕ
  lowerCap : ℕ
  upperCap : ℕ
  work : ℕ → ℕ
  clearanceFloor : ℕ
  sizeFloor : ℕ
  padding_le : early.padding ≤ basePadding
  length_pos : 0 < length
  length_period : (M : ℕ) ∣ length
  work_mono : Monotone work

namespace RealizedMovieSizing

variable {M : ℕ+} {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor} (B : RealizedMovieSizing early)

def localCount (K : ℕ) : ℕ := B.ordinaryCap + K * early.runCount + B.lowerCap + B.upperCap

def collar (K : ℕ) : ℕ := max 1 (B.localCount K) * early.slot

def gap (K : ℕ) : ℕ := max B.collectorGap (B.collar K)

def maxWidth (K B0 : ℕ) : ℕ := eventClusterWorkBound B0 (early.padding + B.collar K) M B.work (3 * K)

def expansion (B0 : ℕ) : ℕ := B0 + 2 * B.basePadding + (M : ℕ)

def FillsScheduledMovie (P : Finset (Box 4)) (movie : Fin 4)
    (K B0 sideBound pairGap groupBound guard buffer : ℕ) : Prop :=
  ∀ (G L : ℕ), early.minimum ≤ G → B.clearanceFloor ≤ G → 0 < L → B.sizeFloor ≤ L →
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (hole : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ K → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M early.minimum B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (G : ℤ)) →
    ∀ (top : ℕ), floor.top ≤ top → top < floor.top + (M : ℕ) →
    ∀ (S : ScheduledDirectionalMovie P A I hole movie M kind floor.bottom top B.length (B.gap K) K
      (B.maxWidth K B0) (B.expansion B0) early.oldSide early.oldCount),
    S.padding = early.padding → S.recodingHeight = B.collar K →
    (∀ c ∈ S.clusters, ∀ count : ℕ, 0 < count → count ≤ B.localCount K →
      let W := S.recodingInterval c
      ∃ T : LiteralMovieChronology W.lower W.upper M, T.count = count ∧
        (∀ k < T.count, early.slot ≤ (T.cell k).width) ∧
        (∀ k, k + 1 < T.count → (T.cell k).width = early.slot)) →
    ∀ (W : ScheduledMovieRealization S),
    W.expansion = B.expansion B0 → W.minSide = early.runSide → W.portBound = early.runCount →
    (∀ r : PhysicalRunIndex I kind,
      ∃ R : ProtectedRunSource P A (hole r.val) movie (physicalRunAxis r).val
        M floor.bottom top W.expansion W.minSide W.portBound buffer (S.band (S.assign r))
        (runTowardCollector (S.band (S.assign r)) S.time.lo),
        W.packet r = R.packet ∧
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (sideBound : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (pairGap : ℤ)) ∧
        (∀ p, (W.minSide : ℤ) ≤ (R.packet.port p).upper (physicalRunAxis r).val -
          (R.packet.port p).lower (physicalRunAxis r).val) ∧
        (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
          (pairGap : ℤ) ≤ (R.packet.port p).lower j - A.lower j ∧
          (pairGap : ℤ) ≤ A.upper j - (R.packet.port p).upper j) ∧
        ∃ G : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          G.HasBoundedFootprints groupBound) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 → FiniteRegionTiling P (A.finsetCells \ W.rawPhysical)

end RealizedMovieSizing





end ContinuousRectangleTilings


