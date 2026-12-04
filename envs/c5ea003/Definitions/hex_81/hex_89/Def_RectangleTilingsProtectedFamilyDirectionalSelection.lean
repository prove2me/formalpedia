-- Prove2me | Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
-- name    : RectangleTilingsProtectedFamilyDirectionalSelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:12:50.263309+00:00
-- url     : https://prove2.me/theorems/81890c46-b559-5d28-8d22-d542493b95b8
-- title:
--   RectangleTilingsProtectedFamilyDirectionalSelection

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_dc.hex_a0.Def_RectangleTilingsCompactRequestIdentity
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests

/-!
# Directional admissibility is determined by the actual finite chart

Every nonempty carrier-owner intersection has a site in the bounded
relative support. At that site the finite normalized chart records the
entire actual owner box. Thus all literal widths, designated kinds and
boundary gaps can be checked before coherent family selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical



namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def ChartDirectional (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {L H : ℕ} (code : NormalizedCoarseChartCode 4 L H) (M g0 B0 G : ℕ) : Prop :=
  ∀ U ∈ T.packets, ∀ k : Fin U.geometry.count, ∀ delta : ↥(latticeCube 4 L),
    delta.val ∈ (U.geometry.box k).cells →
    DirectionalHoleAdmissible (decodeRelativeBox (code delta))
      (literalBoxIntersection (U.geometry.box k) (decodeRelativeBox (code delta)))
      movie M g0 B0 G (U.hole_kind k)

def PhysicalDirectional (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (p : Site 4) (M g0 B0 G : ℕ) : Prop :=
  ∀ U ∈ T.packets, ∀ k : Fin U.geometry.count, ∀ owner : Site 4,
    (∃ z, z ∈ ((U.geometry.box k).translate p).cells ∧ z ∈ (F.boxAt x owner).cells) →
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection ((U.geometry.box k).translate p) (F.boxAt x owner))
      movie M g0 B0 G (U.hole_kind k)





end RelativeProtectedPacketFamily





end ContinuousRectangleTilings


