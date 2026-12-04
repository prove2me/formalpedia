-- Prove2me | Definitions.hex_1f.hex_7e.Def_RectangleTilingsChosenRunCandidateLabels
-- name    : RectangleTilingsChosenRunCandidateLabels
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:31:57.72377+00:00
-- url     : https://prove2.me/theorems/1f7edf84-634b-5726-9306-32bf55d1ab0e
-- title:
--   RectangleTilingsChosenRunCandidateLabels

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
import Definitions.hex_a5.hex_5f.Def_RectangleTilingsChosenRunVector
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Selected real route edges belong to the actual candidate schedule

Every selected route owner is an actual slot of its realized class.
The real macro source lies in the proved incoming chart of each slot.
This constructs the literal source/class/axis/two-owner incoming label.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem assignedBox_lower_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    {D : HalfOpenLatticeBox d} (hD : ∃ w, F.boxAt x w = D) : F.boxAt x D.lower = D := by
  obtain ⟨w, rfl⟩ := hD
  have hlow : (F.boxAt x w).lower ∈ (F.boxAt x w).cells := by
    intro j
    have h := (F.boxAt_width x w j).1
    exact ⟨le_rfl, by have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _; omega⟩
  exact F.boxAt_agrees_on_box x hlow

theorem actual_class_owner_incoming_chart {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (R : Box d) (phase : Offset R) (margin : ℕ)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site d) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) {D : HalfOpenLatticeBox d}
    (hD : D ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin hx source label).family.assembledBox)) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 D.lower := by
  let T := localCatalogueFamily F x R phase reach margin hx source label
  obtain ⟨z, hz, hzD⟩ := Finset.mem_image.mp hD
  have href : F.boxAt x D.lower = D := assignedBox_lower_reference F x ⟨z, hzD⟩
  have hzTarget : z ∈ (F.boxAt x D.lower).cells := by
    rw [href, ← hzD]
    exact F.boxAt_contains x z
  rw [← T.family.cells_partition] at hz
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
  exact catalogue_source_owner_mem_incoming_chart F x R phase reach margin source D.lower
    (localWitnessBoxes F x R phase reach source) hx hscale label t ((mem_runGeometryCells _ _).mp ht) hzTarget

theorem WholeClassRunTuple.owner_mem_actual_class_slots
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (phase : Offset R) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family = data.family.translate source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (D : Fin (data.route i hi).count) :
    ((data.route i hi).owner D).translate source ∈ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) := by
  obtain ⟨template, _, _, hrod⟩ := data.template.exists_of_eq_translate hfamily
  have howner : ((data.route i hi).owner D).translate source ∈
      actualCarrierSlots F x (runGeometryCells ((data.route i hi).region.translate source)) := by
    rw [data.full_actual_owner_cover F margin hexcl hmesh hreach x source hreal i hi]
    exact Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz, hzOwner⟩ := Finset.mem_image.mp howner
  have hzRod : z ∈ (template.rod i).cells := by
    rw [hrod i, ← data.rod_eq i hi]
    exact (mem_runGeometryCells _ _).mp hz
  exact Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (template.rod_subset i hzRod), hzOwner⟩



theorem WholeClassRunTuple.exists_actual_incoming_edge_encoding
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach) (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (source : Site 4) (hcanonical : (F.boxAt x source).lower=source)
    (hreal : data.IsRealized F margin hexcl x source)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (target : Fin (data.route i hi).count) :
    ∃ phase : Offset R,
    ∃ encode : (Fin (data.route i hi).count × Fin (data.route i hi).count) ↪
        IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower,
      relativeRunPhase R phase source=data.phase ∧ ∀ e,
      (encode e).1.1.val=F.boxAt x source ∧ jointLabelRankCode (encode e).1.2.1.val=data.rank ∧
      (encode e).1.2.2.1.val=((data.route i hi).owner e.1).translate source ∧ (encode e).1.2.2.2=i.succ ∧
      (encode e).2.val=((data.route i hi).owner e.2).translate source ∧
      allPhaseIncomingRunCode F x R reach margin (((data.route i hi).owner target).translate source).lower
        ⟨phase, encode e⟩ ∈ actualRunCandidateCodes F R reach margin x (((data.route i hi).owner target).translate source).lower := by
  obtain ⟨phase, joint, hphase, hrank, hfamily⟩ := hreal.1
  have hslot (v : Fin (data.route i hi).count) := data.owner_mem_actual_class_slots F margin hexcl hmesh hreach
    x source hreal phase joint hfamily i hi v
  have hchart (v : Fin (data.route i hi).count) : ((data.route i hi).owner v).translate source ∈
      localWitnessBoxes F x R phase reach source :=
    localCatalogueFamily_slots_subset F x R phase reach margin (hexcl x phase) source joint hmesh hreach (hslot v)
  have hsource := actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source joint hscale (hslot target)
  let sourceBox : HalfOpenLatticeBox 4 := ⟨source, (F.boxAt x source).upper⟩
  have hsourceBox : sourceBox=F.boxAt x source := HalfOpenLatticeBox.ext hcanonical.symm rfl
  have hsourceMem : sourceBox ∈ nearbyAssignedBoxes F x 5 (((data.route i hi).owner target).translate source).lower := by
    rw [hsourceBox]
    exact hsource
  let encode : (Fin (data.route i hi).count × Fin (data.route i hi).count) ↪
      IncomingRunTransferLabel F x R phase reach margin (((data.route i hi).owner target).translate source).lower := {
    toFun := fun e => ⟨⟨⟨sourceBox, hsourceMem⟩, joint, ⟨_, hchart e.1⟩, i.succ⟩, ⟨_, hchart e.2⟩⟩
    inj' := by
      intro a b he
      apply Prod.ext
      · apply (data.route i hi).owner_injective
        apply HalfOpenLatticeBox.translate_injective source
        exact congrArg (fun label => label.1.2.2.1.val) he
      · apply (data.route i hi).owner_injective
        apply HalfOpenLatticeBox.translate_injective source
        exact congrArg (fun label => label.2.val) he }
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hslot target)
  have href := assignedBox_lower_reference F x ⟨z, hz⟩
  have htarget : (F.boxAt x (((data.route i hi).owner target).translate source).lower).lower =
      (((data.route i hi).owner target).translate source).lower := by rw [href]
  refine ⟨phase, encode, hphase, ?_⟩
  intro e
  refine ⟨hsourceBox, hrank, rfl, rfl, rfl, ?_⟩
  unfold actualRunCandidateCodes
  rw [if_pos htarget]
  exact Finset.mem_image.mpr ⟨⟨phase, encode e⟩, by simp, rfl⟩



end ContinuousRectangleTilings


