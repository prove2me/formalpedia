-- Prove2me | Definitions.hex_3e.hex_bb.Def_RectangleTilingsProtectedFamilyOwnerWindows
-- name    : RectangleTilingsProtectedFamilyOwnerWindows
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:11:05.419573+00:00
-- url     : https://prove2.me/theorems/3ebb527b-577f-535f-be52-b341464b409a
-- title:
--   RectangleTilingsProtectedFamilyOwnerWindows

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
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

/-!
# Actual finite owner windows for normalized protected families

Only canonical source anchors within `(R+3)*scale` can meet an owner.
Packing these anchors into actual regulated boxes bounds their number by
the existing scale independent chart bound. Carrier counts multiply by
the per-source bound, with no finite-range-selection cardinal in the bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {nearFactor gap window extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)

def positiveFamilyOwnerSources (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) : Finset (Site 4) :=
  ((latticeCube 4 ((R + 3) * F.scale)).image (fun z => owner + z)).filter
    (fun p => (family x p).packets.Nonempty)









def positiveFamilyOwnerUnion (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) : Finset (Site 4) :=
  (positiveFamilyOwnerSources F family R x owner).biUnion (fun p => (family x p).positiveRegion.atAnchor p)





end

end ContinuousRectangleTilings


