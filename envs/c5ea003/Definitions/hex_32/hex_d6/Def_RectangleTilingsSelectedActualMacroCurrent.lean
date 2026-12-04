-- Prove2me | Definitions.hex_32.hex_d6.Def_RectangleTilingsSelectedActualMacroCurrent
-- name    : RectangleTilingsSelectedActualMacroCurrent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:15:21.4907+00:00
-- url     : https://prove2.me/theorems/32d66e77-e310-51b4-939e-50a7be1163ee
-- title:
--   RectangleTilingsSelectedActualMacroCurrent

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
import Definitions.hex_9f.hex_59.Def_RectangleTilingsOwnerCatalogueMacroCurrent
import Definitions.hex_db.hex_d4.Def_RectangleTilingsCompactRequestClassEquiv
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates

/-!
# The exact all-phase macrocurrent of the coherently selected classes

Actual labels force a `some` output of the whole-class selector. Relative
phase and numerical joint ranks identify its literal family uniquely.
The full signed macrocurrent therefore uses exactly those selected cores
and selected rods, without an independent template-choice premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem actual_label_has_selected_whole_class
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    ∃ data : WholeClassRunTuple P R M base h0 A window N,
      selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source = some data ∧
      data.IsRealized F margin hexcl x source ∧
      data.phase = relativeRunPhase R phase source ∧ data.rank = jointLabelRankCode label.val ∧
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
        data.family.translate source := by
  have hv := hvalid (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source
  cases hs : selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source with
  | none =>
    rw [hs] at hv
    exact False.elim (hv ⟨phase, label, rfl, rfl⟩)
  | some data =>
    rw [hs] at hv
    obtain ⟨real, hphase, hrank⟩ := hv
    obtain ⟨phase', label', hp, hr, hf⟩ := real.1
    have hph : phase' = phase := relativeRunPhase_injective R source (hp.trans hphase)
    subst phase'
    have hl : label' = label := Subtype.ext (jointLabelRankCode_injective (hr.trans hrank))
    subst label'
    exact ⟨data, rfl, real, hphase, hrank, hf⟩

def selectedActualClassData
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    WholeClassRunTuple P R M base h0 A window N :=
  (actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase source label).choose





end ContinuousRectangleTilings


