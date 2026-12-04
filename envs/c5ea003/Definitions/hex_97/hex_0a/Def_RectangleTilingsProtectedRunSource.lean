-- Prove2me | Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
-- name    : RectangleTilingsProtectedRunSource
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:57.60537+00:00
-- url     : https://prove2.me/theorems/970a0b26-fc9d-5551-930a-be3ad183613b
-- title:
--   RectangleTilingsProtectedRunSource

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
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
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! An oriented actual source keeps one physical reserve, and every
outlet has an independently protected far normal endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ProtectedRunSource (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M : ℕ+) (bottom top expansion a K buffer : ℕ)
    (band : EventInterval) (forward : Bool) where
  packet : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band
  normal_periodic : ∀ p, (packet.port p).lower normal < (packet.port p).upper normal ∧
    (M : ℤ) ∣ (packet.port p).upper normal - (packet.port p).lower normal
  on_face : ∀ p, (if forward then (packet.port p).upper movie else (packet.port p).lower movie) =
    (if forward then band.upper else band.lower)
  far_port_end : ∀ p, (buffer : ℤ) ≤ (packet.port p).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (packet.port p).upper normal
  boundary_ports : ∀ p,
    ((packet.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (packet.port p).lower normal - B.lower normal) ∧
    ((packet.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (packet.port p).upper normal)







end ContinuousRectangleTilings


