-- Prove2me | Definitions.hex_9a.hex_00.Def_RectangleTilingsNormalizeRunRouting
-- name    : RectangleTilingsNormalizeRunRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:58.236483+00:00
-- url     : https://prove2.me/theorems/9a00f1af-c3a7-5762-85bf-ff1b769d5dae
-- title:
--   RectangleTilingsNormalizeRunRouting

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
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_df.hex_ad.Def_RectangleTilingsRelativeRunPackets
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_0f.hex_83.Def_RectangleTilingsChargeTranslationCatalogue
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance

/-!
# Encode actual whole-interval routes as normalized metadata

Reindexing preserves literal route weights and all interval balances.
Normalization translates the real run and owner list and removes the
source monomial from the actual edge weights.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def CommonIntervalOwnerRouting.reindex {nearFactor gap : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (e : W ≃ V) :
    CommonIntervalOwnerRouting F x P B i (fun D => owner (e D)) where
  weight D E := T.weight (e D) (e E)
  adjacent := fun D E => T.adjacent (e D) (e E)
  transverse := fun D E => T.transverse (e D) (e E)
  balance := by
    intro z hzlo hzhi D
    rw [e.sum_comp (fun E => T.weight E (e D)), e.sum_comp (fun E => T.weight (e D) E)]
    exact T.balance z hzlo hzhi (e D)

def CommonIntervalOwnerRouting.normalize {nearFactor gap M A window N n : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : Fin n → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hcount : n ≤ N) (hpositive : ∀ j, B.lower j < B.upper j) (hinjective : Function.Injective owner)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u anchor) :
    RelativeRunRouting P i M A window N where
  count := n
  count_le := hcount
  region := B.translate (-anchor)
  region_positive := by
    intro j
    change -anchor j+B.lower j < -anchor j+B.upper j
    have h := hpositive j
    omega
  region_bound := by
    intro u hu
    rw [runGeometryCells_translate_image] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h := (coordinateDistLE_iff_sub_mem_cube v anchor).mp (hbound v hv)
    simpa only [show -anchor+v = v-anchor by abel] using h
  owner D := (owner D).translate (-anchor)
  owner_injective := by
    intro D E he
    exact hinjective (HalfOpenLatticeBox.translate_injective (-anchor) he)
  weight D E := chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (T.weight D E)
  weights_mem := by
    intro D E
    exact hP.normalized_actual_run_weight_mem_catalogue i M A hMpos hM anchor (T.weight D E) (hweights D E) false

theorem CommonIntervalOwnerRouting.normalize_isRealized {nearFactor gap M A window N n : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} {owner : Fin n → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hcount : n ≤ N) (hpositive : ∀ j, B.lower j < B.upper j) (hinjective : Function.Injective owner)
    (hweights : ∀ D E, T.weight D E ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A)))
    (anchor : Site 4) (hbound : ∀ u ∈ runGeometryCells B, CoordinateDistLE window u anchor)
    (hcover : actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) = Finset.univ.image owner) :
    (T.normalize hP hMpos hM hcount hpositive hinjective hweights anchor hbound).IsRealized F x anchor := by
  have hB : B = (B.translate (-anchor)).translate anchor := by
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  have ho : owner = (fun D => ((owner D).translate (-anchor)).translate anchor) := by
    funext D
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  refine ⟨T.congr_geometry hB ho, ?_, ?_⟩
  · intro D E
    rw [CommonIntervalOwnerRouting.congr_geometry_weight]
    change T.weight D E = chargeShift (deleteAxisPalette P i) (Fin.removeNth i anchor)
      (chargeShift (deleteAxisPalette P i) (-Fin.removeNth i anchor) (T.weight D E))
    rw [chargeShift_add, add_neg_cancel, chargeShift_zero]
  · change actualCarrierSlots F x
      ((runGeometryCells (literalSliceBox (B.translate (-anchor)) i ((B.translate (-anchor)).lower i))).image
        (fun u => anchor+u)) =
      Finset.univ.image (fun D => ((owner D).translate (-anchor)).translate anchor)
    have hs := literalSliceBox_translate B (-anchor) i (B.lower i)
    change literalSliceBox (B.translate (-anchor)) i ((B.translate (-anchor)).lower i) =
      (literalSliceBox B i (B.lower i)).translate (-anchor) at hs
    rw [hs, runGeometryCells_translate_image, siteImage_translate_add, add_neg_cancel]
    simp only [zero_add, Finset.image_id', HalfOpenLatticeBox.translate_add, add_neg_cancel,
      HalfOpenLatticeBox.translate_zero]
    exact hcover

theorem actual_owner_fin_enumeration {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (U : Finset (Site 4)) :
    ∃ e : Fin (actualCarrierSlots F x U).card ≃ ↥(actualCarrierSlots F x U),
      Function.Injective (fun D => (e D).val) ∧
      Finset.univ.image (fun D => (e D).val) = actualCarrierSlots F x U := by
  let e : Fin (actualCarrierSlots F x U).card ≃ ↥(actualCarrierSlots F x U) :=
    (Equiv.cast (congrArg (fun n => Fin n) (Fintype.card_coe (actualCarrierSlots F x U)).symm)).trans
      (Fintype.equivFin ↥(actualCarrierSlots F x U)).symm
  refine ⟨e, ?_, ?_⟩
  · intro D E he
    exact e.injective (Subtype.ext he)
  · ext D
    constructor
    · rintro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact (e k).property
    · intro h
      exact Finset.mem_image.mpr ⟨e.symm ⟨D, h⟩, Finset.mem_univ _, by simp⟩

end ContinuousRectangleTilings


