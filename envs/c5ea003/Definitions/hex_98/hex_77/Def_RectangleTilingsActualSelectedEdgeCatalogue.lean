-- Prove2me | Definitions.hex_98.hex_77.Def_RectangleTilingsActualSelectedEdgeCatalogue
-- name    : RectangleTilingsActualSelectedEdgeCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:18:53.330482+00:00
-- url     : https://prove2.me/theorems/987760ba-991b-5901-aba5-29f1b158045c
-- title:
--   RectangleTilingsActualSelectedEdgeCatalogue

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
import Definitions.hex_e1.hex_01.Def_RectangleTilingsRunRequestEdgeEquiv
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_32.hex_d6.Def_RectangleTilingsSelectedActualMacroCurrent
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_d6.hex_d8.Def_RectangleTilingsActualSelectedClassCatalogue
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport

/-!
# Exact finite incoming selected-edge catalogues

The actual finite source/class catalogue and the selected route's genuine
finite owner indices enumerate the nonzero directed edges without repeats.
The active-request equivalence reindexes their entire vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def chosenRunEdgeFiniteCode {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (e : ChosenDirectedRunEdge data) :
    Fin 4 × Fin N × Fin N :=
  (e.axis, ⟨e.fromIndex.val, lt_of_lt_of_le e.fromIndex.isLt (data.route e.axis e.active).count_le⟩,
    ⟨e.toIndex.val, lt_of_lt_of_le e.toIndex.isLt (data.route e.axis e.active).count_le⟩)

theorem chosenRunEdgeFiniteCode_injective
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) : Function.Injective (chosenRunEdgeFiniteCode data) := by
  rintro ⟨i, hi, D, E⟩ ⟨j, hj, D', E'⟩ he
  have hij : i = j := congrArg Prod.fst he
  subst j
  have hh : hi = hj := Subsingleton.elim _ _
  subst hj
  have hD : D = D' := Fin.ext (congrArg (fun k => k.2.1.val) he)
  have hE : E = E' := Fin.ext (congrArg (fun k => k.2.2.val) he)
  subst D'
  subst E'
  rfl

instance {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) : Fintype (ChosenDirectedRunEdge data) :=
  Fintype.ofInjective (chosenRunEdgeFiniteCode data) (chosenRunEdgeFiniteCode_injective data)

abbrev NonzeroChosenRunEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) :=
  { e : ChosenDirectedRunEdge data // (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0 }

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

abbrev IncomingSelectedRunEdgeIndex :=
  Σ cls : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
    NonzeroChosenRunEdge (selectedActualClassData F margin hexcl selected hvalid x cls.1 cls.2.1.val.lower cls.2.2)

def incomingSelectedRunEdge (r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference) :
    SelectedNonzeroRunEdgeIndex F selected x := by
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference r.1.2.1.property
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1.1 r.1.2.1.val.lower r.1.2.2).choose_spec
  exact ⟨r.1.2.1.val.lower, relativeRunPhase R r.1.1 r.1.2.1.val.lower, jointLabelRankCode r.1.2.2.val,
    selectedActualClassData F margin hexcl selected hvalid x r.1.1 r.1.2.1.val.lower r.1.2.2,
    congrArg HalfOpenLatticeBox.lower href, hs.1, r.2.val, r.2.property⟩



def incomingSelectedRunEdgeCatalogue : Finset (SelectedNonzeroRunEdgeIndex F selected x) :=
  Finset.univ.image (incomingSelectedRunEdge F margin hexcl selected hvalid x reference)



def incomingOriginalRunRequestCatalogue {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) :
    Finset (ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :=
  (incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference).map
    (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid).symm.toEmbedding



end

end ContinuousRectangleTilings


