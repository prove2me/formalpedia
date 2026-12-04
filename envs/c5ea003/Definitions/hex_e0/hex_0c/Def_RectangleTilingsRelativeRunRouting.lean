-- Prove2me | Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
-- name    : RectangleTilingsRelativeRunRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:24.795851+00:00
-- url     : https://prove2.me/theorems/e00c5f08-04f0-500d-ab6c-de6125740a86
-- title:
--   RectangleTilingsRelativeRunRouting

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
import Definitions.hex_df.hex_ad.Def_RectangleTilingsRelativeRunPackets
import Definitions.hex_0f.hex_83.Def_RectangleTilingsChargeTranslationCatalogue
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting

/-!
# Whole actual run routes in normalized finite metadata

The stored route has a literal bounded run, a complete injective owner
list and edge weights in a fixed translation-closed alphabet. Its
realization predicate identifies a real whole-interval route and the
complete actual bottom-slice owner set.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def CommonIntervalOwnerRouting.congr_geometry {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B B' : HalfOpenLatticeBox 4} {i : Fin 4} {owner owner' : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hB : B=B') (ho : owner=owner') :
    CommonIntervalOwnerRouting F x P B' i owner' := by
  cases hB
  cases ho
  exact T

theorem CommonIntervalOwnerRouting.congr_geometry_weight {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B B' : HalfOpenLatticeBox 4} {i : Fin 4} {owner owner' : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hB : B=B') (ho : owner=owner') (D E : V) :
    (T.congr_geometry hB ho).weight D E = T.weight D E := by
  cases hB
  cases ho
  rfl

structure RelativeRunRouting (P : Finset (Box 4)) (i : Fin 4) (M A window N : ℕ) where
  count : ℕ
  count_le : count ≤ N
  region : HalfOpenLatticeBox 4
  region_positive : ∀ j, region.lower j < region.upper j
  region_bound : ∀ u ∈ runGeometryCells region, u ∈ latticeCube 4 window
  owner : Fin count → HalfOpenLatticeBox 4
  owner_injective : Function.Injective owner
  weight : Fin count → Fin count → RectangleChargeRing (deleteAxisPalette P i)
  weights_mem : ∀ D E, weight D E ∈ normalizedActualRunWeightCatalogue P i M A

def RelativeRunRouting.bottom {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) : HalfOpenLatticeBox 4 :=
  literalSliceBox data.region i (data.region.lower i)

def RelativeRunRouting.IsRealized {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ∃ T : CommonIntervalOwnerRouting F x P (data.region.translate anchor) i (fun D => (data.owner D).translate anchor),
    (∀ D E, T.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) (data.weight D E)) ∧
    actualCarrierSlots F x ((runGeometryCells data.bottom).image (fun u => anchor+u)) =
      Finset.univ.image (fun D => (data.owner D).translate anchor)

theorem RelativeRunRouting.bottom_subset {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) : runGeometryCells data.bottom ⊆ runGeometryCells data.region := by
  intro u hu
  apply (mem_runGeometryCells _ _).mpr
  exact ((mem_literalSliceBox data.region i (data.region.lower i) ⟨le_rfl, data.region_positive i⟩ u).mp
    ((mem_runGeometryCells _ _).mp hu)).1

theorem RelativeRunRouting.isRealized_congr {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    data.IsRealized F x p ↔ data.IsRealized F y q := by
  have transport {x y : FreeBinaryShift 4} {p q : Site 4}
      (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
      (hreal : data.IsRealized F x p) : data.IsRealized F y q := by
    obtain ⟨T, hweight, hcover⟩ := hreal
    have hboxes : ∀ u ∈ runGeometryCells (data.region.translate p),
        F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
      intro u hu
      rw [runGeometryCells_translate_image] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      apply normalizedCoarseChartCode_site_transport F he
      intro j
      simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube v).mp (data.region_bound v hv) j
    have hproject : Fin.removeNth i (q-p)+Fin.removeNth i p = Fin.removeNth i q := by
      funext j
      change q (i.succAbove j)-p (i.succAbove j)+p (i.succAbove j) = q (i.succAbove j)
      omega
    have hroute : ∃ T' : CommonIntervalOwnerRouting F y P (data.region.translate q) i (fun D => (data.owner D).translate q),
        ∀ D E, T'.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i q) (data.weight D E) := by
      have hB : (data.region.translate p).translate (q-p) = data.region.translate q := by
        rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
      have ho : (fun D => ((data.owner D).translate p).translate (q-p)) = (fun D => (data.owner D).translate q) := by
        funext D
        rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
      refine ⟨(T.transport y (q-p) hboxes).congr_geometry hB ho, ?_⟩
      intro D E
      rw [CommonIntervalOwnerRouting.congr_geometry_weight]
      change chargeShift _ _ (T.weight D E) = _
      rw [hweight, chargeShift_add, hproject]
    obtain ⟨T', hweight'⟩ := hroute
    refine ⟨T', hweight', ?_⟩
    have hbottom : ∀ u ∈ (runGeometryCells data.bottom).image (fun u => p+u),
        F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      apply hboxes
      rw [runGeometryCells_translate_image]
      exact Finset.mem_image.mpr ⟨v, data.bottom_subset hv, rfl⟩
    have hs := actualCarrierSlots_transport F x y (q-p)
      ((runGeometryCells data.bottom).image (fun u => p+u)) hbottom
    rw [siteImage_translate_add, sub_add_cancel, hcover, Finset.image_image] at hs
    simpa only [Function.comp_def, HalfOpenLatticeBox.translate_add, sub_add_cancel] using hs
  exact ⟨transport he, transport he.symm⟩

def RelativeRunRouting.routing {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) :
    CommonIntervalOwnerRouting F x P (data.region.translate anchor) i (fun D => (data.owner D).translate anchor) :=
  hreal.choose

theorem RelativeRunRouting.routing_weight {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) (D E : Fin data.count) :
    (data.routing F x anchor hreal).weight D E =
      chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor) (data.weight D E) := hreal.choose_spec.1 D E

theorem RelativeRunRouting.routing_owner_cover {nearFactor gap : ℕ} {P : Finset (Box 4)} {i : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P i M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F x anchor) :
    actualCarrierSlots F x ((runGeometryCells data.bottom).image (fun u => anchor+u)) =
      Finset.univ.image (fun D => (data.owner D).translate anchor) := hreal.choose_spec.2









end ContinuousRectangleTilings


