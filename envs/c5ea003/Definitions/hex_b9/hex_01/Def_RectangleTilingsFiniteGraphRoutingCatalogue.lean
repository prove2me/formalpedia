-- Prove2me | Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
-- name    : RectangleTilingsFiniteGraphRoutingCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:05:18.701485+00:00
-- url     : https://prove2.me/theorems/b9019400-f958-5bc0-8370-cfd270bd9268
-- title:
--   RectangleTilingsFiniteGraphRoutingCatalogue

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting

/-!
# Uniform finite routing weights on bounded finite actual owner graphs

For each finite labelled graph, root and vertex-charge vector one routing
is fixed. There are only finitely many such templates on at most N
vertices. Transporting through an enumeration of the actual owners gives
a finite transfer alphabet independent of their physical coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem finite_graph_routing_finite_catalogue {V A : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup A] (catalogue : Finset A) :
    ∃ weights : Finset A, ∀ (adj : V → V → Prop) (r : V),
      (∀ v, Relation.ReflTransGen adj r v) → ∀ charge : V → A,
      (∀ v, charge v ∈ catalogue) → (∑ v, charge v) = 0 →
      ∃ f : V → V → A,
        (∀ u v, f u v ≠ 0 → adj u v) ∧
        (∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v) ∧
        (∀ u v, f u v ∈ weights) := by
  classical
  let vectors : Finset (V → A) := Fintype.piFinset (fun _ => catalogue)
  let route (g : V → V → Bool) (r : V) (q : V → A) : V → V → A :=
    if h : (∀ v, Relation.ReflTransGen (fun u v => g u v = true) r v) ∧ (∑ v, q v) = 0 then
      (exists_edge_weights_of_zero_vertex_sum (fun u v => g u v = true) r h.1 q h.2).choose
    else 0
  let weights := (Finset.univ : Finset (V → V → Bool)).biUnion (fun g =>
    (Finset.univ : Finset V).biUnion (fun r => vectors.biUnion (fun q =>
      (Finset.univ : Finset (V × V)).image (fun e => route g r q e.1 e.2))))
  refine ⟨weights, fun adj r hconn charge hcharge hzero => ?_⟩
  let g (u v : V) := decide (adj u v)
  have hconn' (v : V) : Relation.ReflTransGen (fun u v => g u v = true) r v :=
    (hconn v).mono (fun u v h => by simp only [g, decide_eq_true_eq]; exact h)
  have hmem : charge ∈ vectors := Fintype.mem_piFinset.mpr hcharge
  have hroute : route g r charge =
      (exists_edge_weights_of_zero_vertex_sum (fun u v => g u v = true) r hconn' charge hzero).choose :=
    dif_pos ⟨hconn', hzero⟩
  obtain ⟨hf, hb⟩ :=
    (exists_edge_weights_of_zero_vertex_sum (fun u v => g u v = true) r hconn' charge hzero).choose_spec
  refine ⟨route g r charge, ?_, hroute.symm ▸ hb, ?_⟩
  · intro u v h
    have hg := hf u v (hroute ▸ h)
    simpa only [g, decide_eq_true_eq] using hg
  · intro u v
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨charge, hmem, ?_⟩⟩⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩

/-- A single alphabet works for every graph with at most N vertices,
regardless of the vertex type or its physical labels. -/
theorem bounded_graph_routing_finite_catalogue {A : Type*} [AddCommGroup A]
    (N : ℕ) (catalogue : Finset A) :
    ∃ weights : Finset A, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V ≤ N → ∀ (adj : V → V → Prop) (r : V),
      (∀ v, Relation.ReflTransGen adj r v) → ∀ charge : V → A,
      (∀ v, charge v ∈ catalogue) → (∑ v, charge v) = 0 →
      ∃ f : V → V → A,
        (∀ u v, f u v ≠ 0 → adj u v) ∧
        (∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v) ∧
        (∀ u v, f u v ∈ weights) := by
  classical
  have hex (n : Fin (N + 1)) := finite_graph_routing_finite_catalogue (V := Fin n.val) catalogue
  choose W hW using hex
  refine ⟨(Finset.univ : Finset (Fin (N + 1))).biUnion W, ?_⟩
  intro V _ _ hV adj r hconn charge hcharge hzero
  let n : Fin (N + 1) := ⟨Fintype.card V, Nat.lt_succ_of_le hV⟩
  let e : V ≃ Fin n.val := Fintype.equivFin V
  let adj' (u v : Fin n.val) := adj (e.symm u) (e.symm v)
  let charge' (u : Fin n.val) := charge (e.symm u)
  have hconn' (v : Fin n.val) : Relation.ReflTransGen adj' (e r) v := by
    have h : Relation.ReflTransGen adj' (e r) (e (e.symm v)) :=
      (hconn (e.symm v)).lift e (fun u v h => by
      simpa only [adj', Equiv.symm_apply_apply] using h)
    simpa only [Equiv.apply_symm_apply] using h
  have hcharge' (v : Fin n.val) : charge' v ∈ catalogue := hcharge (e.symm v)
  have hzero' : (∑ v : Fin n.val, charge' v) = 0 := by
    change (∑ v : Fin n.val, charge (e.symm v)) = 0
    rw [e.symm.sum_comp]
    exact hzero
  obtain ⟨f, hf, hb, hw⟩ := hW n adj' (e r) hconn' charge' hcharge' hzero'
  refine ⟨fun u v => f (e u) (e v), ?_, ?_, ?_⟩
  · intro u v h
    simpa only [adj', Equiv.symm_apply_apply] using hf (e u) (e v) h
  · intro v
    rw [e.sum_comp (fun u => f u (e v)), e.sum_comp (fun u => f (e v) u)]
    simpa only [charge', Equiv.symm_apply_apply] using hb (e v)
  · intro u v
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ _, hw (e u) (e v)⟩

def actualRunWeightCatalogue (P : Finset (Box 4)) (i : Fin 4) (M N : ℕ) :
    Finset (RectangleChargeRing (deleteAxisPalette P i)) :=
  (bounded_graph_routing_finite_catalogue.{0, 0} N (boxChargeCatalogueThree (deleteAxisPalette P i) M)).choose

/-- Canonical finite-graph templates can be used for a real rectangular
run while retaining its actual transverse supports at every exact height. -/
theorem exists_common_interval_routing_in_catalogue {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (hB : B.cells.Nonempty) (i : Fin 4)
    (hstable : NormalOwnerInvariant F x B i) (N : ℕ)
    (hN : Fintype.card (CommonIntervalSlot F x B i) ≤ N)
    (hzero : finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i (B.lower i) (runGeometryCells B)) = 0) :
    ∃ routing : CommonIntervalOwnerRouting F x P B i
        (fun D : CommonIntervalSlot F x B i => D.val),
      ∀ D E, routing.weight D E ∈ actualRunWeightCatalogue P i M N := by
  classical
  let a := B.lower i
  have ha : B.lower i ≤ a ∧ a < B.upper i := by
    obtain ⟨z, hz⟩ := hB
    exact ⟨le_rfl, (hz i).1.trans_lt (hz i).2⟩
  let U := runGeometryCells (literalSliceBox B i a)
  let charge (D : CommonIntervalSlot F x B i) :=
    finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i a (actualCarrierFragment F x (runGeometryCells B) D.val))
  obtain ⟨u, hu⟩ := hB
  have hroot : Function.update u i a ∈ U := (mem_runGeometryCells _ _).mpr
    ((mem_literalSliceBox B i a ha _).mpr
      ⟨mem_box_normal_update B hu i a ha, Function.update_self ..⟩)
  let r : CommonIntervalSlot F x B i :=
    ⟨F.boxAt x (Function.update u i a), Finset.mem_image.mpr ⟨_, hroot, rfl⟩⟩
  have hcharge (D : CommonIntervalSlot F x B i) :
      charge D ∈ boxChargeCatalogueThree (deleteAxisPalette P i) M := by
    apply actual_owner_slice_charge_mem_catalogue F x hP M hMpos hM B D.val _ i a
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp D.property
    exact ⟨z, hz⟩
  have hsum : ∑ D, charge D = 0 := by
    calc
      _ = ∑ D : CommonIntervalSlot F x B i, finiteRegionCharge (deleteAxisPalette P i)
          (projectedRegionSlice i a (actualCarrierFragment F x U D.val)) := by
        apply Finset.sum_congr rfl
        intro D _
        exact congrArg (finiteRegionCharge (deleteAxisPalette P i))
          (projected_literalSlice_fragment F x B i a ha D.val).symm
      _ = 0 := by
        simp only [← projectedSliceChargeMap_finiteRegion]
        change (∑ D : CommonIntervalSlot F x B i,
          projectedSliceChargeMap P i a (actualCarrierVector F x P U D.val)) = 0
        rw [← map_sum, Finset.sum_coe_sort, actualCarrierVector_sum,
          projectedSliceChargeMap_finiteRegion, projected_literalSlice B i a ha]
        exact hzero
  obtain ⟨f, hf, hb, hw⟩ :=
    (bounded_graph_routing_finite_catalogue N
      (boxChargeCatalogueThree (deleteAxisPalette P i) M)).choose_spec hN
      (fun D E : CommonIntervalSlot F x B i => ActualCarrierOwnersAdjacent F x U D.val E.val)
      r (actualCarrierOwners_connected F x (literalSliceBox B i a) r) charge hcharge hsum
  refine ⟨⟨f, ?_, ?_, ?_⟩, hw⟩
  · intro D E hne z hzlo hzhi
    exact hstable.transport_slice_edge ha ⟨hzlo, hzhi⟩ (hf D E hne)
  · intro D E hne
    exact (hf D E hne).transverse_face i a (fun z hz =>
      literalSliceBox_normal B i a ((mem_runGeometryCells _ _).mp hz))
  · intro z hzlo hzhi D
    exact (hb D).trans (congrArg (finiteRegionCharge (deleteAxisPalette P i))
      (hstable.slice_fragment_eq ha ⟨hzlo, hzhi⟩ D.val))

/-- The transfer alphabet depends only on the fixed arithmetic palette
and the proved coarse-chart bound, not on a real owner's coordinates,
normal interval, grid phase or eventual coarse scale. -/
theorem exists_actual_run_routing_in_fixed_catalogue
    {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (h0pos : 0 < h0) (hMpos : 0 < M) (i : Fin 4) (hi : T.tails i ≠ 0)
    (A : ℕ) (hscale : ∀ k, (R k : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ k, (original.val k : ℤ) ∣ (R k : ℤ))
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) :
    ∃ routing : CommonIntervalOwnerRouting F x P (T.rod i) i
        (fun D : CommonIntervalSlot F x (T.rod i) i => D.val),
      ∀ D E, routing.weight D E ∈
        actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4 + A)) := by
  apply exists_common_interval_routing_in_catalogue F x hP M hMpos hM (T.rod i)
    (T.rod_nonempty h0pos hMpos i hi) i
    (actual_variable_run_normalOwnerInvariant F x R phase reach margin hexcl owner q hmesh hreach T i hi)
    (actualCoarseChartBound 4 (4 + A))
    (actual_run_slice_slot_card_le F x R phase reach margin hexcl owner q hmesh hreach T hMpos i hi
      A hscale hreachScale)
  exact actual_variable_run_projected_neutral F x R phase reach margin hexcl owner q T original hAR
    (fun k => hM original.val original.property k) i ((T.rod i).lower i)

def signedRunTransfer {A : Type*} [Neg A] (negative : Bool) (c : A) : A :=
  if negative then -c else c

def signedActualRunWeightCatalogue (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ) :
    Finset (RectangleChargeRing (deleteAxisPalette P i)) := by
  classical
  let W := actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4 + A))
  exact W ∪ W.image Neg.neg

theorem signedRunTransfer_mem_catalogue (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ)
    (c : RectangleChargeRing (deleteAxisPalette P i))
    (hc : c ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4 + A))) (negative : Bool) :
    signedRunTransfer negative c ∈ signedActualRunWeightCatalogue P i M A := by
  classical
  cases negative with
  | false => exact Finset.mem_union_left _ hc
  | true => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)











end ContinuousRectangleTilings


