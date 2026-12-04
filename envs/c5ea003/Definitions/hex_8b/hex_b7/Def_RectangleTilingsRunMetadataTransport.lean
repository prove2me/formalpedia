-- Prove2me | Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
-- name    : RectangleTilingsRunMetadataTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:57.319605+00:00
-- url     : https://prove2.me/theorems/8bb7326c-403b-529c-b914-daddb484a766
-- title:
--   RectangleTilingsRunMetadataTransport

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
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly

/-!
# Literal charge and routing metadata under physical transport

Physical charges transform by translation monomials. Normalizing at the
real source anchor makes the complete actual owner-fragment vector
invariant, including its literal support.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def chargeShift {d : ℕ} (P : Finset (Box d)) (g : Site d) : RectangleChargeRing P →+ RectangleChargeRing P where
  toFun c := Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) * c
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem chargeShift_add {d : ℕ} (P : Finset (Box d)) (g h : Site d) (c : RectangleChargeRing P) :
    chargeShift P g (chargeShift P h c) = chargeShift P (g+h) c := by
  change _ * (_ * c) = _ * c
  rw [latticeMonomial_add, map_mul, mul_assoc]

theorem chargeShift_zero {d : ℕ} (P : Finset (Box d)) (c : RectangleChargeRing P) : chargeShift P 0 c = c := by
  have hz : latticeMonomial (0 : Site d) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site d))
  change Ideal.Quotient.mk _ (latticeMonomial 0) * c = c
  rw [hz, map_one, one_mul]

theorem chargeShift_cancel {d : ℕ} (P : Finset (Box d)) (g : Site d) (c : RectangleChargeRing P) :
    chargeShift P (-g) (chargeShift P g c) = c := by
  rw [chargeShift_add, neg_add_cancel, chargeShift_zero]

theorem chargeShift_injective {d : ℕ} (P : Finset (Box d)) (g : Site d) : Function.Injective (chargeShift P g) := by
  intro a b he
  have h := congrArg (chargeShift P (-g)) he
  simpa only [chargeShift_cancel] using h

theorem HalfOpenLatticeBox.translate_injective {d : ℕ} (g : Site d) :
    Function.Injective (fun B : HalfOpenLatticeBox d => B.translate g) := by
  intro B C he
  have h := congrArg (fun B : HalfOpenLatticeBox d => B.translate (-g)) he
  simpa only [HalfOpenLatticeBox.translate_neg_cancel] using h

theorem actualCarrierFragment_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d)
    (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierFragment F y (U.image (fun u => g+u)) (D.translate g) =
      (actualCarrierFragment F x U D).image (fun u => g+u) := by
  ext z
  simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, howner⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    apply HalfOpenLatticeBox.translate_injective g
    exact (hboxes u hu).symm.trans howner
  · rintro ⟨u, ⟨hu, howner⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (hboxes u hu).trans (congrArg (fun B => B.translate g) howner)⟩



theorem actualCarrierSlots_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d) (U : Finset (Site d))
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierSlots F y (U.image (fun u => g+u)) =
      (actualCarrierSlots F x U).image (fun D => D.translate g) := by
  simp only [actualCarrierSlots, Finset.image_image]
  apply Finset.image_congr
  intro u hu
  exact hboxes u hu

def normalizedActualCarrierVector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (anchor : Site d) (U : Finset (Site d)) (D : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  chargeShift P (-anchor) (actualCarrierVector F x P U D)



theorem projectedRegionSlice_translate_image (i : Fin 4) (z : ℤ) (U : Finset (Site 4)) (g : Site 4) :
    projectedRegionSlice i (g i+z) (U.image (fun u => g+u)) =
      (projectedRegionSlice i z U).image (fun v => Fin.removeNth i g + v) := by
  unfold projectedRegionSlice
  rw [Finset.filter_image]
  simp only [Pi.add_apply, add_right_inj]
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro u _
  rfl

theorem actualProjectedSliceCharge_transport {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x y : FreeBinaryShift 4) (P : Finset (Box 4))
    (g : Site 4) (U : Finset (Site 4)) (D : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i (g i+z) (actualCarrierFragment F y (U.image (fun u => g+u)) (D.translate g))) =
      chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
        (finiteRegionCharge (deleteAxisPalette P i) (projectedRegionSlice i z (actualCarrierFragment F x U D))) := by
  rw [actualCarrierFragment_transport F x y g U D hboxes, projectedRegionSlice_translate_image,
    finiteRegionCharge_translate_image]
  rfl

theorem LatticeUnitAdjacent.translate {d : ℕ} {u v : Site d} (h : LatticeUnitAdjacent u v) (g : Site d) :
    LatticeUnitAdjacent (g+u) (g+v) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨i, ?_, fun j hj => by simp only [Pi.add_apply, hrest j hj]⟩
  simp only [Pi.add_apply]
  omega

theorem ActualCarrierOwnersAdjacent.transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (g : Site d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g)
    (hadj : ActualCarrierOwnersAdjacent F x U D E) :
    ActualCarrierOwnersAdjacent F y (U.image (fun u => g+u)) (D.translate g) (E.translate g) := by
  obtain ⟨hne, u, hu, v, hv, hunit, hD, hE⟩ := hadj
  refine ⟨fun he => hne (HalfOpenLatticeBox.translate_injective g he),
    g+u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, g+v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    hunit.translate g, ?_, ?_⟩
  · rw [hboxes u hu, hD]
  · rw [hboxes v hv, hE]

theorem literalSliceBox_translate {d : ℕ} (B : HalfOpenLatticeBox d) (g : Site d) (i : Fin d) (z : ℤ) :
    literalSliceBox (B.translate g) i (g i+z) = (literalSliceBox B i z).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases hji : j=i
    · subst j
      simp only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
        HalfOpenLatticeBox.translate, Pi.add_apply] <;> omega
    · simp only [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hji,
        HalfOpenLatticeBox.translate, Pi.add_apply]

/-- One route transports through the whole original literal interval.
The transverse monomial shifts every edge weight coherently. -/
def CommonIntervalOwnerRouting.transport {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (y : FreeBinaryShift 4) (g : Site 4)
    (hboxes : ∀ u ∈ runGeometryCells B, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    CommonIntervalOwnerRouting F y P (B.translate g) i (fun D => (owner D).translate g) where
  weight D E := chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) (T.weight D E)
  adjacent := by
    intro D E hne z hzlo hzhi
    have hweight : T.weight D E ≠ 0 := by
      intro he
      exact hne (by rw [he, map_zero])
    have hzlo' : B.lower i ≤ z-g i := by change g i+B.lower i ≤ z at hzlo; omega
    have hzhi' : z-g i < B.upper i := by change z < g i+B.upper i at hzhi; omega
    have hregion : runGeometryCells (literalSliceBox (B.translate g) i z) =
        (runGeometryCells (literalSliceBox B i (z-g i))).image (fun u => g+u) := by
      have hs := literalSliceBox_translate B g i (z-g i)
      rw [show g i+(z-g i) = z by omega] at hs
      rw [hs, runGeometryCells_translate_image]
    rw [hregion]
    apply ActualCarrierOwnersAdjacent.transport F x y g _ _ _ _ (T.adjacent D E hweight (z-g i) hzlo' hzhi')
    intro u hu
    exact hboxes u ((mem_runGeometryCells B u).mpr
      (((mem_literalSliceBox B i (z-g i) ⟨hzlo', hzhi'⟩ u).mp ((mem_runGeometryCells _ _).mp hu)).1))
  transverse := by
    intro D E hne
    have hweight : T.weight D E ≠ 0 := by
      intro he
      exact hne (by rw [he, map_zero])
    obtain ⟨j, hji, hface, htangent⟩ := T.transverse D E hweight
    refine ⟨j, hji, ?_, ?_⟩
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] using hface
    · intro k hkj
      have hk := htangent k hkj
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
      omega
  balance := by
    intro z hzlo hzhi D
    have hzlo' : B.lower i ≤ z-g i := by change g i+B.lower i ≤ z at hzlo; omega
    have hzhi' : z-g i < B.upper i := by change z < g i+B.upper i at hzhi; omega
    have h := congrArg (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)) (T.balance (z-g i) hzlo' hzhi' D)
    simp only [map_sub, map_sum] at h
    have hc := actualProjectedSliceCharge_transport F x y P g (runGeometryCells B) (owner D) i (z-g i) hboxes
    rw [show g i+(z-g i) = z by omega, ← runGeometryCells_translate_image B g] at hc
    exact h.trans hc.symm





















def VariableRunTemplate.translate {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (g : Site d) : VariableRunTemplate (C.translate g) M base h0 where
  core := T.core
  tails := T.tails
  side_eq := T.side_eq
  bounds := T.bounds
  short_preserved := T.short_preserved
  active_variable := T.active_variable

theorem VariableRunTemplate.translate_rod {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (g : Site d) (i : Fin d) :
    (T.translate g).rod i = (T.rod i).translate g := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    simp only [VariableRunTemplate.rod, VariableRunTemplate.translate, AlignedAnchorClass.translate,
      runGeometryRod, runGeometryBox, HalfOpenLatticeBox.translate, Pi.add_apply]
    abel

theorem VariableRunTemplate.exists_of_eq_translate {d M base h0 : ℕ} {C D : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) {g : Site d} (h : D = C.translate g) :
    ∃ T' : VariableRunTemplate D M base h0,
      T'.core = T.core ∧ T'.tails = T.tails ∧ ∀ i, T'.rod i = (T.rod i).translate g := by
  subst D
  exact ⟨T.translate g, rfl, rfl, T.translate_rod g⟩

theorem localCatalogueFamily_assembled_sites_near {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (margin : ℕ) (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (label : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) {u : Site d}
    (hu : u ∈ (localCatalogueFamily F x R phase reach margin hx owner label).family.assembledBox.cells) :
    CoordinateDistLE (5*F.scale) u owner := by
  let T := localCatalogueFamily F x R phase reach margin hx owner label
  have hu' : u ∈ runGeometryCells T.family.assembledBox := (mem_runGeometryCells _ _).mpr hu
  rw [← T.family.cells_partition] at hu'
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hu'
  have huCopy := (mem_runGeometryCells _ _).mp ht
  rw [T.copy_box t] at huCopy
  let index := T.lower+offsetVector t
  have hwidth : (macroIndexBlockTranslate index T.shape).WidthAtMost 1 := by
    intro i
    have h := T.shape_width i
    change index i+T.shape.upper i-(index i+T.shape.lower i) ≤ (1 : ℤ)
    omega
  have hlow : (macroIndexBlockTranslate index T.shape).lower = index := by
    change index+T.shape.lower = index
    rw [T.shape_lower, add_zero]
  have hnear := macroCarrierBox_point_near_lower R phase hwidth hmesh huCopy
  rw [hlow] at hnear
  have hindex : periodicGridAnchor R phase index ∈ (F.boxAt x owner).cells :=
    (mem_actualOwnerIndexDomain F x R phase owner index).mp (Finset.mem_filter.mp (T.index_mem t)).1
  have h := hnear.triangle (actual_coarse_site_near_reference F x owner hindex)
  simpa only [show 2*F.scale+3*F.scale = 5*F.scale by omega] using h



end ContinuousRectangleTilings


