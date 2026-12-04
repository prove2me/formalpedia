-- Prove2me | Definitions.hex_47.hex_6e.Def_RectangleTilingsCompactSourceTargets
-- name    : RectangleTilingsCompactSourceTargets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:20:28.988511+00:00
-- url     : https://prove2.me/theorems/476eff20-a158-55e9-8f12-85801eb71cab
-- title:
--   RectangleTilingsCompactSourceTargets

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
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_66.hex_35.Def_RectangleTilingsChosenCompactRequests
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Actual compact source targets from the complete finite key

The bounded core is kept at its literal position relative to the actual
request anchor. Its vector uses actual coarse-owner assignment, rather
than intersection with an arbitrary unverified owner box.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def normalizedRelativeRegionVector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (P : Finset (Box d))
    (x : FreeBinaryShift d) (p : Site d) (U : Finset (Site d))
    (H : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  normalizedActualCarrierVector F x P p (U.image (fun z => p + z)) (H.translate p)



section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def relativeCompactCoreRegion (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) : Finset (Site 4) :=
  (runGeometryBox (c.source.lower + data.family.origin) data.template.core).finsetCells





def compactCodeRegion (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) : Finset (Site 4) :=
  match decodeRunCandidateCoordinates R code with
  | none => ∅
  | some c => match selected c.sourcePhase c.rank x (p + c.source.lower) with
    | none => ∅
    | some data => if c.IsChosenCompactCore (some data) then relativeCompactCoreRegion c data else ∅





def compactCodeTarget {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  signedRunTransfer negative (normalizedRelativeRegionVector F P x p (compactCodeRegion selected x p code) H)





def compactSourceTarget {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p,
    compactCodeTarget F selected negative x p code H



end

end ContinuousRectangleTilings


