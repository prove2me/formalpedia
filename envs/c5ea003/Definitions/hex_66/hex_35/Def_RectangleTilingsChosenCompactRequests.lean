-- Prove2me | Definitions.hex_66.hex_35.Def_RectangleTilingsChosenCompactRequests
-- name    : RectangleTilingsChosenCompactRequests
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:12:02.30711+00:00
-- url     : https://prove2.me/theorems/66356041-3cb6-523c-8084-e59e1fd5f82c
-- title:
--   RectangleTilingsChosenCompactRequests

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
import Definitions.hex_a4.hex_0c.Def_RectangleTilingsProtectedFamilyResiduals
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_08.hex_91.Def_RectangleTilingsChosenActiveRequestCompleteness
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests

/-!
# The actual selected compact-core request field

The unique kind-zero descriptor at the owner of the class origin records
the selected whole class. This filter is finite, locally constant and
equivariant, and every actual selected class contributes its literal core.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

def RunCandidateCoordinates.IsChosenCompactCore
    {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (c : RunCandidateCoordinates R) : Option (WholeClassRunTuple P R M base h0 A window N) → Prop
  | none => False
  | some data => data.phase = c.sourcePhase ∧ data.rank = c.rank ∧
      c.kind = 0 ∧ c.fromOwner = c.toOwner ∧ c.fromOwner.lower = 0 ∧
      c.source.lower + data.family.origin ∈ c.fromOwner.cells

def chosenCompactCoreTest {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) : Bool :=
  match decodeRunCandidateCoordinates R code with
  | none => false
  | some c => decide (c.IsChosenCompactCore (selected c.sourcePhase c.rank x (anchor + c.source.lower)))





def chosenCompactCoreRequests {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).filter (fun code => chosenCompactCoreTest selected x anchor code = true)





theorem mem_chosenCompactCoreRequests_iff
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) :
    code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor ↔
      code ∈ actualRunCandidateCodes F R reach margin x anchor ∧ ∃ c,
        decodeRunCandidateCoordinates R code = some c ∧
        c.IsChosenCompactCore (selected c.sourcePhase c.rank x (anchor + c.source.lower)) := by
  rw [chosenCompactCoreRequests, Finset.mem_filter]
  apply and_congr Iff.rfl
  cases hc : decodeRunCandidateCoordinates R code <;> simp [chosenCompactCoreTest, hc]



theorem WholeClassRunTuple.core_has_chosen_compact_request
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source)
    (hselected : selected data.phase data.rank x source = some data) :
    let anchor := (F.boxAt x (source + data.family.origin)).lower
    ∃ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor,
      ∃ c : RunCandidateCoordinates R, decodeRunCandidateCoordinates R code = some c ∧
        c.source.lower = source - anchor ∧ c.sourcePhase = data.phase ∧ c.rank = data.rank := by
  let owner := F.boxAt x (source + data.family.origin)
  let anchor := owner.lower
  obtain ⟨phase, label, hphase, hsource, hrank, hfrom, hkind, hto, hcode⟩ :=
    data.exists_actual_incoming_core_encoding F margin hexcl hmesh hreach hscale x source hcanonical hreal
  let allLabel : AllPhaseIncomingRunLabel F x R reach margin anchor := ⟨phase, label⟩
  let c := actualIncomingRunCoordinates F x R margin anchor allLabel
  let code := allPhaseIncomingRunCode F x R reach margin anchor allLabel
  have hs : c.source.lower = source - anchor := by
    change -anchor + label.1.1.val.lower = source - anchor
    rw [hsource, hcanonical]
    abel
  have hsa : anchor + c.source.lower = source := by rw [hs]; abel
  have hp : c.sourcePhase = data.phase := by
    rw [actualIncomingRunCoordinates_sourcePhase]
    change relativeRunPhase R phase label.1.1.val.lower = data.phase
    rw [hsource, hcanonical]
    exact hphase
  have hr : c.rank = data.rank := hrank
  have hf : c.fromOwner = owner.translate (-anchor) := by
    change label.1.2.2.1.val.translate (-anchor) = _
    rw [hfrom]
  have ht : c.toOwner = owner.translate (-anchor) := by
    change label.2.val.translate (-anchor) = _
    rw [hto]
  have hcore : c.IsChosenCompactCore (some data) := by
    refine ⟨hp.symm, hr.symm, hkind, hf.trans ht.symm, ?_, ?_⟩
    · rw [hf]
      exact neg_add_cancel _
    · rw [hf, hs]
      have hz : -anchor + (source + data.family.origin) ∈ (owner.translate (-anchor)).cells :=
        (owner.mem_translate_iff (-anchor) (source + data.family.origin)).mpr
          (F.boxAt_contains x (source + data.family.origin))
      convert hz using 1
      abel
  have hchoose : selected c.sourcePhase c.rank x (anchor + c.source.lower) = some data := by
    rw [hp, hr, hsa]
    exact hselected
  have hmem : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x anchor := by
    apply (mem_chosenCompactCoreRequests_iff F margin selected x anchor code).mpr
    refine ⟨hcode, c, decode_actual_incoming_run_code F x R margin anchor allLabel, ?_⟩
    rw [hchoose]
    exact hcore
  exact ⟨code, hmem, c, decode_actual_incoming_run_code F x R margin anchor allLabel, hs, hp, hr⟩





theorem decoded_candidate_fromOwner_is_assigned {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4)
    (margin : ℕ) (anchor : Site 4) {code : ℕ}
    (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code = some c) :
    ∃ w, F.boxAt x w = c.fromOwner.translate anchor := by
  obtain ⟨label, _, hlabel⟩ := actual_candidate_code_readback F x R margin anchor hc
  have he : c = actualIncomingRunCoordinates F x R margin anchor label :=
    Option.some.inj (hdecode.symm.trans hlabel)
  cases he
  have hr := actualWitnessChart_real (F.boxAt x) R label.1 reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R label.1 label.2.1.1.val.lower))
    label.2.1.2.2.1.property
  change ∃ w, F.boxAt x w = (label.2.1.2.2.1.val.translate (-anchor)).translate anchor
  rw [HalfOpenLatticeBox.translate_add, add_neg_cancel]
  simpa only [HalfOpenLatticeBox.translate_zero] using hr

/-- Readback proves that this request is at the actual owner of its core
origin, as opposed to merely a nearby candidate owner. -/
theorem chosen_compact_core_owner_readback
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (anchor : Site 4) {code : ℕ} {c : RunCandidateCoordinates R}
    {data : WholeClassRunTuple P R M base h0 A window N}
    (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hcore : c.IsChosenCompactCore (some data)) :
    F.boxAt x (anchor + c.source.lower + data.family.origin) = c.fromOwner.translate anchor ∧
      (F.boxAt x (anchor + c.source.lower + data.family.origin)).lower = anchor := by
  obtain ⟨w, hw⟩ := decoded_candidate_fromOwner_is_assigned F x R margin anchor hc hdecode
  have hz : anchor + c.source.lower + data.family.origin ∈ (F.boxAt x w).cells := by
    rw [hw]
    have hz := (c.fromOwner.mem_translate_iff anchor (c.source.lower + data.family.origin)).mpr hcore.2.2.2.2.2
    simpa only [add_assoc] using hz
  have he := (F.boxAt_agrees_on_box x hz).trans hw
  refine ⟨he, ?_⟩
  rw [he]
  change anchor + c.fromOwner.lower = anchor
  rw [hcore.2.2.2.2.1, add_zero]

end ContinuousRectangleTilings


