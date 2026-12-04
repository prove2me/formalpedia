-- Prove2me | Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
-- name    : RectangleTilingsActualCompactRequests
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:53:53.490223+00:00
-- url     : https://prove2.me/theorems/3a1bc5a8-fc9a-587d-adac-f0f3231a647e
-- title:
--   RectangleTilingsActualCompactRequests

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
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_1f.hex_7e.Def_RectangleTilingsChosenRunCandidateLabels
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport

/-!
# Actual compact sources and jointly indexed palette requests

Every selected compact core has a real incoming class code at the owner of
its literal lower corner. Finite decorations retain compact-component,
axis, endpoint and both directed edge indices. The original-run requests
use their own disjoint decoration. The potential family is allowed to
contain inactive codes; its actual density and continuous coloring remain
uniformly bounded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem AlignedAnchorClass.origin_mem_assembledBox {d : ℕ} (C : AlignedAnchorClass d) :
    C.origin ∈ C.assembledBox.cells := by
  intro i
  change C.origin i ≤ C.origin i ∧ C.origin i <
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  have hp : (0 : ℤ) < (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos (C.fringe i).property (C.count i).property
  exact ⟨le_rfl, by omega⟩

/-- The compact lower-corner owner is a literal owner slot of the selected
whole class, even when every original long tail is absent. -/
theorem WholeClassRunTuple.coreOwner_mem_actual_class_slots
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (source : Site 4)
    (phase : Offset R) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
      data.family.translate source) :
    F.boxAt x (source + data.family.origin) ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) := by
  have hz := (data.family.translate source).origin_mem_assembledBox
  rw [← hfamily] at hz
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  rw [horigin] at hz
  exact Finset.mem_image.mpr ⟨source + data.family.origin, (mem_runGeometryCells _ _).mpr hz, rfl⟩

theorem WholeClassRunTuple.exists_actual_incoming_core_encoding
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower = source)
    (hreal : data.IsRealized F margin hexcl x source) :
    let owner := F.boxAt x (source + data.family.origin)
    ∃ phase : Offset R, ∃ label : IncomingRunTransferLabel F x R phase reach margin owner.lower,
      relativeRunPhase R phase source = data.phase ∧
      label.1.1.val = F.boxAt x source ∧ jointLabelRankCode label.1.2.1.val = data.rank ∧
      label.1.2.2.1.val = owner ∧ label.1.2.2.2 = 0 ∧ label.2.val = owner ∧
      allPhaseIncomingRunCode F x R reach margin owner.lower ⟨phase, label⟩ ∈
        actualRunCandidateCodes F R reach margin x owner.lower := by
  dsimp only
  obtain ⟨phase, joint, hphase, hrank, hfamily⟩ := hreal.1
  let owner := F.boxAt x (source + data.family.origin)
  have hslot := data.coreOwner_mem_actual_class_slots F margin hexcl x source phase joint hfamily
  have hchart : owner ∈ localWitnessBoxes F x R phase reach source :=
    localCatalogueFamily_slots_subset F x R phase reach margin (hexcl x phase) source joint
      hmesh hreach hslot
  have hsource := actual_class_owner_incoming_chart F x R phase margin (hexcl x phase)
    source joint hscale hslot
  let sourceBox : HalfOpenLatticeBox 4 := ⟨source, (F.boxAt x source).upper⟩
  have hsourceBox : sourceBox = F.boxAt x source := HalfOpenLatticeBox.ext hcanonical.symm rfl
  have hsourceMem : sourceBox ∈ nearbyAssignedBoxes F x 5 owner.lower := by
    rw [hsourceBox]
    exact hsource
  let label : IncomingRunTransferLabel F x R phase reach margin owner.lower :=
    ⟨⟨⟨sourceBox, hsourceMem⟩, joint, ⟨owner, hchart⟩, 0⟩, ⟨owner, hchart⟩⟩
  have href : F.boxAt x owner.lower = owner := assignedBox_lower_reference F x ⟨_, rfl⟩
  have htarget : (F.boxAt x owner.lower).lower = owner.lower := by rw [href]
  refine ⟨phase, label, hphase, hsourceBox, hrank, rfl, rfl, rfl, ?_⟩
  unfold actualRunCandidateCodes
  rw [if_pos htarget]
  exact Finset.mem_image.mpr ⟨⟨phase, label⟩, by simp, rfl⟩

/-- The summands are compact components, original run requests, and signed
endpoint corrections with both directed vertex indices. -/
abbrev JointPaletteDecoration (components vertices : ℕ) :=
  Fin components ⊕ (Unit ⊕ (Fin components × Fin 4 × Bool × Fin vertices × Fin vertices))

def decoratedPaletteCode {components vertices : ℕ} (code : ℕ)
    (decoration : JointPaletteDecoration components vertices) : ℕ :=
  Encodable.encode (code, decoration)



def jointPalettePotentialRequests {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (R : Box 4) (reach margin components vertices : ℕ) (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).biUnion (fun code =>
    (Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code))

theorem mem_jointPalettePotentialRequests {nearFactor gap components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (decoration : JointPaletteDecoration components vertices) :
    decoratedPaletteCode code decoration ∈ jointPalettePotentialRequests F R reach margin components vertices x anchor :=
  Finset.mem_biUnion.mpr ⟨code, hcode, Finset.mem_image.mpr ⟨decoration, Finset.mem_univ _, rfl⟩⟩

















end ContinuousRectangleTilings


