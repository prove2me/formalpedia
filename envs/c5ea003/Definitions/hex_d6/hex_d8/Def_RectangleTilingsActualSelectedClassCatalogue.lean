-- Prove2me | Definitions.hex_d6.hex_d8.Def_RectangleTilingsActualSelectedClassCatalogue
-- name    : RectangleTilingsActualSelectedClassCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:15:42.917364+00:00
-- url     : https://prove2.me/theorems/d6d82767-907b-5a2f-a4ba-f474e1b49669
-- title:
--   RectangleTilingsActualSelectedClassCatalogue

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
import Definitions.hex_32.hex_d6.Def_RectangleTilingsSelectedActualMacroCurrent
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_db.hex_d4.Def_RectangleTilingsCompactRequestClassEquiv
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport

/-!
# Exact finite incoming class catalogues and compact request reindexing

Real incoming source boxes, actual phases and actual joint labels embed
without repetitions into the canonical selected class type. The compact
request equivalence reindexes their entire finite vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

abbrev IncomingSelectedClassIndex :=
  Σ phase : Offset R, Σ D : ↥(nearbyAssignedBoxes F x 5 reference),
    ActualOwnerJointLabel F x R phase reach margin D.val.lower

def incomingSelectedClass
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
    SelectedWholeClassIndex F selected x := by
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference r.2.1.property
  have hcan : (F.boxAt x r.2.1.val.lower).lower = r.2.1.val.lower := congrArg HalfOpenLatticeBox.lower href
  refine ⟨(r.2.1.val.lower, relativeRunPhase R r.1 r.2.1.val.lower, jointLabelRankCode r.2.2.val), hcan, ?_⟩
  obtain ⟨data, hdata, _⟩ :=
    actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
  exact ⟨data, hdata⟩



def incomingSelectedClassCatalogue : Finset (SelectedWholeClassIndex F selected x) :=
  Finset.univ.image (incomingSelectedClass F margin hexcl selected hvalid x reference)





def incomingCompactRequestCatalogue {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) :
    Finset (ChosenCompactRequestIndex (reach := reach) F margin selected x) :=
  (incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference).map
    (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).symm.toEmbedding



end

end ContinuousRectangleTilings


