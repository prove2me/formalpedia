-- Prove2me | Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
-- name    : RectangleTilingsNonspanningOrientedRunPackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:17.081994+00:00
-- url     : https://prove2.me/theorems/10e56dea-34dd-5bc6-8fcc-62881d8670eb
-- title:
--   RectangleTilingsNonspanningOrientedRunPackets

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground

/-! Full-span runs are split before source export.  The physical hole and
its scheduled reserve stay whole; only the actual exported ports change. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings

def ScheduledRunPortPacket.weaken {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K a' K' : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (ha : a' ≤ a) (hK : K ≤ K') :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a' K' band where
  toScheduledRunFootprint := R.toScheduledRunFootprint
  count := R.count
  port := R.port
  count_le := R.count_le.trans hK
  port_normal := R.port_normal
  port_minimum := fun p j hj => (Int.ofNat_le.mpr ha).trans (R.port_minimum p j hj)
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

/-- The split-aware packet interface does not force a source to keep both
normal endpoints of the original physical run. -/
structure NonspanningOrientedRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion a K : ℕ) (band : EventInterval)
    (forward : Bool) (buffer gap guard sideBound groupBound : ℕ)
    extends ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  facing : ∀ p, if forward then (port p).upper movie = reserve.upper movie
    else (port p).lower movie = reserve.lower movie
  normal_positive_periodic : ∀ p, (port p).lower normal < (port p).upper normal ∧
    (M : ℤ) ∣ (port p).upper normal - (port p).lower normal
  normal_width : ∀ p, (a : ℤ) ≤ (port p).upper normal - (port p).lower normal
  transverse_clearance : ∀ p j, j ≠ normal → j ≠ movie →
    (gap : ℤ) ≤ (port p).lower j - A.lower j ∧ (gap : ℤ) ≤ A.upper j - (port p).upper j
  normal_buffer : ∀ p, (buffer : ℤ) ≤ (port p).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (port p).upper normal
  normal_ends : ∀ p,
    ((port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (port p).lower normal - B.lower normal) ∧
    ((port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (port p).upper normal)
  side_bound : ∀ p j, j ≠ normal → (port p).upper j - (port p).lower j ≤ (sideBound : ℤ)
  separated : Pairwise fun p q => (port p).SeparatedBy (port q) (gap : ℤ)
  support : RunPortSupportGroups port movie normal guard
  support_bound : support.HasBoundedFootprints groupBound



def NonspanningOrientedRunPacket.weaken {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K a' K' : ℕ} {band : EventInterval}
    {forward : Bool} {buffer gap guard sideBound groupBound buffer' sideBound' groupBound' : ℕ}
    (R : NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a K band
      forward buffer gap guard sideBound groupBound)
    (ha : a' ≤ a) (hK : K ≤ K') (hb : buffer' ≤ buffer)
    (hs : sideBound ≤ sideBound') (hg : groupBound ≤ groupBound') :
    NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a' K' band
      forward buffer' gap guard sideBound' groupBound' where
  toScheduledRunPortPacket := R.toScheduledRunPortPacket.weaken ha hK
  facing := R.facing
  normal_positive_periodic := R.normal_positive_periodic
  normal_width p := (Int.ofNat_le.mpr ha).trans (R.normal_width p)
  transverse_clearance := R.transverse_clearance
  normal_buffer p := (R.normal_buffer p).imp ((Int.ofNat_le.mpr hb).trans) ((Int.ofNat_le.mpr hb).trans)
  normal_ends p := ⟨(R.normal_ends p).1.imp id ((Int.ofNat_le.mpr hb).trans),
    (R.normal_ends p).2.imp id ((Int.ofNat_le.mpr hb).trans)⟩
  side_bound p j hj := (R.side_bound p j hj).trans (Int.ofNat_le.mpr hs)
  separated := R.separated
  support := R.support
  support_bound := R.support_bound.weaken hg



end ContinuousRectangleTilings


