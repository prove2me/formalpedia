-- Prove2me | Definitions.hex_e2.hex_a3.Def_RectangleTilingsActualJointRequestFamilies
-- name    : RectangleTilingsActualJointRequestFamilies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:23:07.121697+00:00
-- url     : https://prove2.me/theorems/e2a34536-6f60-59d7-a13d-7ea86133fb1c
-- title:
--   RectangleTilingsActualJointRequestFamilies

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
import Definitions.hex_9d.hex_fe.Def_RectangleTilingsActualRequestWindows
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_47.hex_6e.Def_RectangleTilingsCompactSourceTargets
import Definitions.hex_66.hex_35.Def_RectangleTilingsChosenCompactRequests
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_66.hex_1b.Def_RectangleTilingsTaggedRunOverlay
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests

/-!
# Joint indexing of all actual tagged source requests

Compact and original-run codes are disjoint by their decoded kind.
Outer tags and finite decorations therefore give a literal injective
packet-label alphabet. The number of actual base requests has a bound
before the physical guard and regulated scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



section

variable {I : Type*} [Fintype I] {nearFactor gap reach : ℕ} {P : Finset (Box 4)}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4)

abbrev ActualSourceRequestIndex :=
  (Σ tag : I, ↥(chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p)) ⊕
    (Σ tag : I, ↥(chosenActiveRunRequests (reach := reach) F margin (selected tag) x p))

def actualSourceRequestBasePair : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p → I × ℕ :=
  Sum.elim (fun j => (j.1, j.2.val)) (fun j => (j.1, j.2.val))





def actualSourcePacketRequestCode {components : ℕ}
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
    (decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3)) : ℕ :=
  taggedRunRequestCode (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p j).1)
    (decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p j).2 decoration)



def actualSourcePotentialPacketRequests (components : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun tag : I =>
    (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p).image
      (taggedRunRequestCode (Fintype.equivFin I tag)))





def actualSourceRequestTarget
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  Sum.elim (fun j => compactCodeTarget F (selected j.1) (negative j.1) x p j.2.val H)
    (fun j => originalRunCodeTarget (selected j.1) hM (negative j.1) x p j.2.val H) j



end

end ContinuousRectangleTilings


