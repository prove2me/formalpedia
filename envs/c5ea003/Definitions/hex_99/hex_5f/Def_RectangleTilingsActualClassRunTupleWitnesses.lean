-- Prove2me | Definitions.hex_99.hex_5f.Def_RectangleTilingsActualClassRunTupleWitnesses
-- name    : RectangleTilingsActualClassRunTupleWitnesses
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:27:03.272793+00:00
-- url     : https://prove2.me/theorems/995ff498-01ca-52fb-8acb-b745cc543294
-- title:
--   RectangleTilingsActualClassRunTupleWitnesses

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
import Definitions.hex_65.hex_71.Def_RectangleTilingsRelativeClassRunTuples
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_9a.hex_00.Def_RectangleTilingsNormalizeRunRouting
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

/-!
# Actual catalogue routes produce realized normalized class/run tuples

The owner enumeration is a bijection with the literal bottom-slice owner
set. The count is the proved actual coarse-chart bound, and the complete
run stays in the proved five-scale source window.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_relative_class_run_tuple_of_actual_route
    {nearFactor gap meshBound reach M base h0 A window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (R : Box 4) (phase : Offset R) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family M base h0)
    (i : Fin 4) (hi : template.tails i ≠ 0) (h0pos : 0 < h0) (hMpos : 0 < M)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale) (hwindow : 5*F.scale ≤ window)
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (routing : CommonIntervalOwnerRouting F x P (template.rod i) i
      (fun D : CommonIntervalSlot F x (template.rod i) i => D.val))
    (hweights : ∀ D E, routing.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A))) :
    ∃ data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)),
      data.IsRealized F margin hexcl x source ∧ data.phase = relativeRunPhase R phase source ∧
      data.rank = jointLabelRankCode label.val ∧
      data.family = (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source) ∧
      data.template.core = template.core ∧ data.template.tails = template.tails := by
  let B := template.rod i
  let U := runGeometryCells (literalSliceBox B i (B.lower i))
  obtain ⟨e, hinjective, hcover⟩ := actual_owner_fin_enumeration F x U
  have hcount : (actualCarrierSlots F x U).card ≤ actualCoarseChartBound 4 (4+A) := by
    simpa only [CommonIntervalSlot, Fintype.card_coe] using
      actual_run_slice_slot_card_le F x R phase reach margin (hexcl x phase) source label hmesh hreach template hMpos
        i hi A hscale hreachScale
  obtain ⟨z, hz⟩ := template.rod_nonempty h0pos hMpos i hi
  have hpositive (j : Fin 4) : B.lower j < B.upper j := lt_of_le_of_lt (hz j).1 (hz j).2
  have hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u source := by
    intro u hu
    exact (localCatalogueFamily_assembled_sites_near F x R phase margin (hexcl x phase) source label hscale
      (template.rod_subset i ((mem_runGeometryCells _ _).mp hu))).mono hwindow
  let routingFin := routing.reindex e
  have hweightsFin : ∀ D E, routingFin.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)) :=
    fun D E => hweights (e D) (e E)
  let normalized : RelativeRunRouting P i M A window (actualCoarseChartBound 4 (4+A)) :=
    routingFin.normalize hP hMpos hM hcount hpositive hinjective hweightsFin source hbound
  have hreal : normalized.IsRealized F x source :=
    routingFin.normalize_isRealized hP hMpos hM hcount hpositive hinjective hweightsFin source hbound hcover.symm
  let data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)) := {
    phase := relativeRunPhase R phase source
    rank := jointLabelRankCode label.val
    family := (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)
    template := template.translate (-source)
    active := hi
    route := normalized
    rod_eq := (template.translate_rod (-source) i).symm }
  refine ⟨data, ⟨?_, hreal⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨phase, label, rfl, rfl, ?_⟩
  change (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
    ((localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source)).translate source
  rw [AlignedAnchorClass.translate_add, add_neg_cancel, AlignedAnchorClass.translate_zero]

/-- The witness comes from the existing real finite-graph route theorem,
with the original template and all physical interval data retained. -/
theorem exists_actual_relative_class_run_tuple
    {nearFactor gap meshBound reach M base h0 A window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (R : Box 4) (phase : Offset R) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (label : ActualOwnerJointLabel F x R phase reach margin source)
    (template : VariableRunTemplate (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family M base h0)
    (i : Fin 4) (hi : template.tails i ≠ 0) (h0pos : 0 < h0) (hMpos : 0 < M)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale) (hwindow : 5*F.scale ≤ window)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    ∃ data : RelativeClassRunTuple P R i M base h0 A window (actualCoarseChartBound 4 (4+A)),
      data.IsRealized F margin hexcl x source ∧ data.phase = relativeRunPhase R phase source ∧
      data.rank = jointLabelRankCode label.val ∧
      data.family = (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.translate (-source) ∧
      data.template.core = template.core ∧ data.template.tails = template.tails := by
  obtain ⟨routing, hweights⟩ := exists_actual_run_routing_in_fixed_catalogue F x R phase reach margin (hexcl x phase)
    source label hmesh hreach template h0pos hMpos i hi A hscale hreachScale hP original hAR hM
  exact exists_relative_class_run_tuple_of_actual_route F x P R phase margin hexcl source label template i hi h0pos hMpos
    hmesh hreach hscale hreachScale hwindow hP hM routing hweights

end ContinuousRectangleTilings


