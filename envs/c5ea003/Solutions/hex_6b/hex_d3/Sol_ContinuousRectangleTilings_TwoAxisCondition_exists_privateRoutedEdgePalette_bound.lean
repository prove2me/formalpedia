-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_privateRoutedEdgePalette_bound
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:06:04.918482+00:00
-- url     : https://prove2.me/submissions/7ddee500-65dd-4339-ba1d-38f2bde8e8a9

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_04.hex_8b.Def_RectangleTilingsProtectedRunPlacement
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Theorems.hex_71.hex_16.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positive_run_face_packet

/-!
# Positive packet requests for actual run routing

Packet counts are fixed for a finite projected charge alphabet before lane
origins, lane gaps or literal normal lengths are selected. Physical owner
identification is certified by explicit coordinate window containment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators









theorem projectedExtrusionChargeMap_axisShift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    (j : Fin 3) (level : ℤ) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    projectedExtrusionChargeMap P i start L hL (projectedAxisShift (deleteAxisPalette P i) j level c) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
        projectedExtrusionChargeMap P i start L hL c := by
  refine Quotient.inductionOn' c ?_
  intro f
  change projectedExtrusionChargeMap P i start L hL
      (projectedAxisShift (deleteAxisPalette P i) j level
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)) =
    Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
      projectedExtrusionChargeMap P i start L hL
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)
  have hm : projectedAxisShift (deleteAxisPalette P i) j level
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Pi.single j level) * f) := by
    rw [map_mul]
    exact congrArg (fun a => a * Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)
      (faceChargeMonomial_axis (deleteAxisPalette P i) j level).symm
  rw [hm, projectedExtrusionChargeMap_mk, projectedExtrusionChargeMap_mk]
  simp only [map_mul, insertedLaurentCharge_monomial]
  have hs : insertZeroSite i (Pi.single j level) = (Pi.single (i.succAbove j) level : Site 4) := by
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i 0 (Pi.single j level) = _
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp [(Fin.succAbove_ne i j).symm]
    · funext k
      change (Pi.single j level : Site 3) k =
        (Pi.single (i.succAbove j) level : Site 4) (i.succAbove k)
      by_cases hkj : k = j
      · subst k; simp
      · have hne : i.succAbove k ≠ i.succAbove j := fun he => hkj (Fin.succAbove_right_injective he)
        simp [hkj, hne]
  rw [hs]
  ring

theorem projectedExtrusionChargeMap_cancel_face_shift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    (j : Fin 3) (level : ℤ) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
      projectedExtrusionChargeMap P i start L hL
        (projectedAxisShift (deleteAxisPalette P i) j (-level) c) =
      projectedExtrusionChargeMap P i start L hL c := by
  rw [projectedExtrusionChargeMap_axisShift]
  rw [← mul_assoc, ← map_mul, ← latticeMonomial_add]
  have he : (Pi.single (i.succAbove j) level : Site 4) + Pi.single (i.succAbove j) (-level) = 0 := by
    funext k; by_cases hk : k = i.succAbove j <;> simp [hk]
  rw [he]
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (1 : LaurentRing 4) * _ = _
  rw [map_one, one_mul]



theorem TwoAxisCondition.exists_centered_positive_run_packet {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :
    ∃ m : ℕ, ∀ origin gap start L hML,
      Nonempty (CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) := by
  obtain ⟨m, hm⟩ := hP.exists_positive_run_face_packet i axes M a hMpos ha haM hM c
  refine ⟨m, fun origin gap start L hML => ?_⟩
  obtain ⟨tile, box, hd, hn, hg, hf, hface, hlane, ht, hneg, hpos⟩ := hm origin gap start L hML
  exact ⟨⟨tile, box, hd, hn, hg, hf, hface, hlane, ht, hneg, hpos⟩⟩

/-- Uniform positive carrier count for a finite transfer alphabet. This
bound is selected before every lane origin, lane gap and normal length. -/
theorem TwoAxisCondition.uniform_centered_run_packet_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M a : ℕ)
    (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))) :
    ∃ K : ℕ, ∀ axes : Fin 3 ≃ Fin 3, ∀ c ∈ W, ∃ m ≤ K,
      ∀ origin gap start L hML,
        Nonempty (CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) := by
  classical
  let index := (Fin 3 ≃ Fin 3) × ↥W
  have hex (v : index) := hP.exists_centered_positive_run_packet i v.1 M a hMpos ha haM hM v.2.val
  choose m hm using hex
  refine ⟨Finset.univ.sup m, fun axes c hc => ⟨m (axes, ⟨c, hc⟩), ?_, hm (axes, ⟨c, hc⟩)⟩⟩
  exact Finset.le_sup (Finset.mem_univ _)





theorem TwoAxisCondition.uniform_shifted_run_packet_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M a : ℕ)
    (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))) :
    ∃ K : ℕ, ∀ axes : Fin 3 ≃ Fin 3, ∀ c ∈ W, ∀ level : ℤ, ∃ m ≤ K,
      ∀ origin gap start L hML,
        Nonempty (CenteredPositiveRunPacket P i axes M a hM
          (projectedAxisShift (ContinuousRectangleTilings.deleteAxisPalette P i) (axes 0) (-level) c)
          origin gap start L hML m) := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M := by
    intro A hA j
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hM B hB (i.succAbove j)
  obtain ⟨K, hK⟩ := hP.uniform_centered_run_packet_bound i M a hMpos ha haM hM
    (faceAdjustedChargeCatalogue Q M W)
  exact ⟨K, fun axes c hc level => hK axes _
    (hQ.axisShift_mem_faceAdjustedCatalogue M hMpos hMQ W c hc (axes 0) (-level))⟩

namespace CenteredPositiveRunPacket

variable {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
  {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
  {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
  {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}





theorem shifted_half_charges (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gap start L hML m) :
    faceLevelCharge P (i.succAbove (axes 0)) level false (T.shiftedRegion level) =
        projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c ∧
      faceLevelCharge P (i.succAbove (axes 0)) level true (T.shiftedRegion level) =
        -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) := by
  constructor
  · rw [shiftedRegion, faceLevelCharge_translate]
    change _ * faceSideCharge P (i.succAbove (axes 0)) false T.region = _
    unfold region
    rw [T.negative]
    exact projectedExtrusionChargeMap_cancel_face_shift P i start L _ (axes 0) level c
  · rw [shiftedRegion, faceLevelCharge_translate]
    change _ * faceSideCharge P (i.succAbove (axes 0)) true T.region = _
    unfold region
    rw [T.positive]
    change Ideal.Quotient.mk (rectangleChargeIdeal P)
      (latticeMonomial (Pi.single (i.succAbove (axes 0)) level)) *
        (-(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML
          (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c))) =
      -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c)
    apply Eq.trans (mul_neg
      (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove (axes 0)) level)))
      (projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c)))
    exact congrArg Neg.neg (projectedExtrusionChargeMap_cancel_face_shift P i start L _ (axes 0) level c)



end CenteredPositiveRunPacket















theorem PairedOwnerPlacement.actual_vector {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d} {j : Fin d} {level : ℤ}
    (h : PairedOwnerPlacement F x U D E j level) (P : Finset (Box d)) (H : HalfOpenLatticeBox d)
    [DecidableEq (HalfOpenLatticeBox d)] :
    actualCarrierVector F x P U H =
      (if H = D then faceLevelCharge P j level false U else 0) +
      (if H = E then faceLevelCharge P j level true U else 0) := by
  classical
  have hneg : actualCarrierFragment F x U D = U.filter (fun u => u j < level) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨hu, ?_⟩
      by_contra hb
      exact h.distinct (he.symm.trans (h.positive u hu (by omega)))
    · rintro ⟨hu, he⟩
      exact ⟨hu, h.negative u hu he⟩
  have hpos : actualCarrierFragment F x U E = U.filter (fun u => level ≤ u j) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨hu, ?_⟩
      by_contra hb
      exact h.distinct ((h.negative u hu (by omega)).symm.trans he)
    · rintro ⟨hu, he⟩
      exact ⟨hu, h.positive u hu he⟩
  by_cases hHD : H = D
  · subst H
    simp only [actualCarrierVector, hneg, faceLevelCharge, Bool.false_eq_true, if_false,
      if_true, h.distinct, add_zero]
  · by_cases hHE : H = E
    · subst H
      simp only [actualCarrierVector, hpos, faceLevelCharge, if_true, hHD, if_false, zero_add]
    · have hempty : actualCarrierFragment F x U H = ∅ := by
        ext u
        simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu he
        by_cases hn : u j < level
        · exact hHD (he.symm.trans (h.negative u hu hn))
        · exact hHE (he.symm.trans (h.positive u hu (by omega)))
      simp only [actualCarrierVector, hempty, finiteRegionCharge, Finset.sum_empty, hHD, hHE,
        if_false, add_zero]

theorem CenteredPositiveRunPacket.shifted_owner_vector
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ} (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gapSize start L hML m)
    (D E : HalfOpenLatticeBox 4)
    (hplace : PairedOwnerPlacement F x (T.shiftedRegion level) D E (i.succAbove (axes 0)) level)
    (H : HalfOpenLatticeBox 4) [DecidableEq (HalfOpenLatticeBox 4)] :
    actualCarrierVector F x P (T.shiftedRegion level) H =
      (if H = D then projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c else 0) +
      (if H = E then -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) else 0) := by
  rw [hplace.actual_vector P H, (T.shifted_half_charges level).1, (T.shifted_half_charges level).2]

theorem CenteredPositiveRunPacket.shifted_placement
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}
    (T : CenteredPositiveRunPacket P i axes M a hM c origin gapSize start L hML m)
    (level : ℤ) (D E : HalfOpenLatticeBox 4) (hne : D ≠ E)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hfit : ∀ k, FitsOrientedSharedFace D E (i.succAbove (axes 0)) level
      ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level))) :
    PairedOwnerPlacement F x (T.shiftedRegion level) D E (i.succAbove (axes 0)) level := by
  classical
  obtain ⟨s, hs⟩ := hD
  obtain ⟨t, ht⟩ := hE
  have hmem {u : Site 4} (hu : u ∈ T.shiftedRegion level) :
      ∃ k, u ∈ ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level)).cells := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact ⟨k, ((T.box k).mem_translate_iff _ _).mpr (((T.box k).mem_finsetCells_iff v).mp hv)⟩
  constructor
  · exact hne
  · intro u hu hneg
    obtain ⟨k, huk⟩ := hmem hu
    have huD := ((hfit k).owner_cells huk).1 hneg
    rw [← hs] at huD
    exact (F.boxAt_agrees_on_box x huD).trans hs
  · intro u hu hpos
    obtain ⟨k, huk⟩ := hmem hu
    have huE := ((hfit k).owner_cells huk).2 hpos
    rw [← ht] at huE
    exact (F.boxAt_agrees_on_box x huE).trans ht

/-- A literal positive packet placed in the displayed coordinate windows
realizes its prescribed entire owner vector, not just its total charge. -/
theorem CenteredPositiveRunPacket.shifted_positive_owner_packet
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ} (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gapSize start L hML m)
    (D E : HalfOpenLatticeBox 4) (hne : D ≠ E)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hfit : ∀ k, FitsOrientedSharedFace D E (i.succAbove (axes 0)) level
      ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level)))
    [DecidableEq (HalfOpenLatticeBox 4)] :
    FiniteRegionTiling P (T.shiftedRegion level) ∧ ∀ H,
      actualCarrierVector F x P (T.shiftedRegion level) H =
        (if H = D then projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c else 0) +
        (if H = E then -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) else 0) := by
  exact ⟨T.shifted_tiling level, fun H => T.shifted_owner_vector F x level D E
    (T.shifted_placement F x level D E hne hD hE hfit) H⟩

























end ContinuousRectangleTilings

end

/-!
# Simultaneous positive run packets at literal shared coarse faces

Finite requests use private blocks of lane slots. Their original normal
intervals are untouched. The room needed for these slots is stated
explicitly and is derived from regulated endpoint separation for actual
adjacent coarse owners.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators































theorem CommonIntervalOwnerRouting.interval_inside_edge_owners
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hpos : B.lower i < B.upper i)
    (D E : V) (hne : T.weight D E ≠ 0) :
    sharedFaceLower (owner D) (owner E) i ≤ B.lower i ∧
      B.upper i ≤ sharedFaceUpper (owner D) (owner E) i := by
  have hcontains (z : ℤ) (hlo : B.lower i ≤ z) (hhi : z < B.upper i) :
      (owner D).lower i ≤ z ∧ z < (owner D).upper i ∧
        (owner E).lower i ≤ z ∧ z < (owner E).upper i := by
    obtain ⟨_, u, hu, v, hv, _, huD, hvE⟩ := T.adjacent D E hne z hlo hhi
    have hui := F.boxAt_contains x u i
    have hvi := F.boxAt_contains x v i
    rw [huD] at hui
    rw [hvE] at hvi
    have huz := literalSliceBox_normal B i z ((mem_runGeometryCells _ _).mp hu)
    have hvz := literalSliceBox_normal B i z ((mem_runGeometryCells _ _).mp hv)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hlo := hcontains (B.lower i) le_rfl hpos
  have hhi := hcontains (B.upper i - 1) (by omega) (by omega)
  change max ((owner D).lower i) ((owner E).lower i) ≤ B.lower i ∧
    B.upper i ≤ min ((owner D).upper i) ((owner E).upper i)
  omega























end ContinuousRectangleTilings

end

/-!
# Positive run room from actual regulated face intervals

The face origin is a literal shared lower endpoint. Actual regulated widths
and tangential overlaps, together with one finite slot budget, derive every
room inequality. No full face-room layout is an input.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical











/-- For a finite projected alphabet, packet size is fixed before every
physical face, private index and literal normal interval. Actual face room
then follows from regulated widths and the scalar capacity budget. -/
theorem TwoAxisCondition.exists_actualRunPalette_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap slots pitch clearance guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (axes : Fin 3 ≃ Fin 3) (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)),
      c ∈ W → ∀ (U : Finset (Site 4)) (D E : HalfOpenLatticeBox 4)
      (_hadj : ActualCarrierOwnersAdjacent F x U D E) (level start : ℤ) (L : ℕ) (hL : M ∣ L),
      1 ≤ nearFactor * F.scale →
      D.upper (run.succAbove (axes 0)) = level → E.lower (run.succAbove (axes 0)) = level →
      (∀ i ≠ run.succAbove (axes 0), sharedFaceLower D E i < sharedFaceUpper D E i) →
      a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∀ slot : Fin slots,
      sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run →
      let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
      ∃ m ≤ K, ∃ packet : CenteredPositiveRunPacket P run axes M a hM
        (projectedAxisShift (ContinuousRectangleTilings.deleteAxisPalette P run) (axes 0) (-level) c)
        (protectedRunOrigin run center pitch clearance slot.val (fun _ => true)) guard start L hL m,
        FiniteRegionTiling P (packet.shiftedRegion level) ∧ ∀ H,
          actualCarrierVector F x P (packet.shiftedRegion level) H =
            (if H = D then projectedRunChargeMap P run M (fun C hC => hM C hC run) start L hL c else 0) +
            (if H = E then -(projectedRunChargeMap P run M (fun C hC => hM C hC run) start L hL c) else 0) := by
  obtain ⟨K, hK⟩ := hP.uniform_shifted_run_packet_bound run M a hMpos ha haM hM W
  refine ⟨K, ?_⟩
  intro nearFactor gap slots pitch clearance guard F x axes c hc U D E hadj level start L hL
    hnear hDface hEface hoverlap hextent hbudget hwidth slot hinterval
  dsimp only
  let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
  have hcenter : center (run.succAbove (axes 0)) = level := by simp [center, actualFacePaletteBase]
  obtain ⟨m, hm, hpacket⟩ := hK axes c hc level
  obtain ⟨packet⟩ := hpacket (protectedRunOrigin run center pitch clearance slot.val (fun _ => true)) guard start L hL
  have hroom := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level start L
    hDface hEface hoverlap hextent hbudget slot hinterval
  have hD : ∃ u, F.boxAt x u = D := by obtain ⟨_, u, _, _, _, _, hu, _⟩ := hadj; exact ⟨u, hu⟩
  have hE : ∃ u, F.boxAt x u = E := by obtain ⟨_, _, _, u, _, _, _, hu⟩ := hadj; exact ⟨u, hu⟩
  refine ⟨m, hm, packet, ?_⟩
  apply packet.shifted_positive_owner_packet F x level D E hadj.1 hD hE
  intro k
  have hfit := packet.protected_fits center pitch clearance slot.val (fun _ => true)
    hm hwidth D E hroom.negative_face hroom.positive_face hroom.negative_room hroom.positive_room
    hroom.literal_interval hroom.private_room k
  simpa only [hcenter, protectedRunBox] using hfit

end ContinuousRectangleTilings

end

/-!
# Run-packet widths independent of private lane separation

The guard cancels from the two lane inequalities. Thus the bounded
transverse widths are at most `2*a*M`, even though private pitch and
separation are chosen later. Face halves retain their minimum depth.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem CenteredPositiveRunPacket.transverse_width_bounds
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (ha : 0 < a) (k : Fin m) (j : Fin 3) :
    (a : ℤ) ≤ (packet.box k).upper (run.succAbove j) - (packet.box k).lower (run.succAbove j) ∧
      (packet.box k).upper (run.succAbove j) - (packet.box k).lower (run.succAbove j) ≤
        2 * ((a * M : ℕ) : ℤ) := by
  refine ⟨packet.fat k j, ?_⟩
  by_cases hj : j = axes 0
  · subst j
    have hh := packet.face k
    omega
  · have hl := packet.lane k j hj
    rw [add_mul, one_mul] at hl
    have hMa : (M : ℤ) ≤ ((a * M : ℕ) : ℤ) := by
      exact_mod_cast (show M ≤ a * M by have hh : 1 ≤ a := ha; nlinarith)
    omega

theorem CenteredPositiveRunPacket.protectedRun_transverse_width_bounds
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (ha : 0 < a) (level : ℤ) (k : Fin m) (j : Fin 4) (hj : j ≠ run) :
    (a : ℤ) ≤ (protectedRunBox packet level k).upper j - (protectedRunBox packet level k).lower j ∧
      (protectedRunBox packet level k).upper j - (protectedRunBox packet level k).lower j ≤
        2 * ((a * M : ℕ) : ℤ) := by
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hj
  have he : (protectedRunBox packet level k).upper (run.succAbove q) -
      (protectedRunBox packet level k).lower (run.succAbove q) =
      (packet.box k).upper (run.succAbove q) - (packet.box k).lower (run.succAbove q) := by
    simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply]
    ring
  rw [he]
  exact packet.transverse_width_bounds ha k q

theorem CenteredPositiveRunPacket.protectedRun_face_depths
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) :
    (a : ℤ) ≤ level - (protectedRunBox packet level k).lower (run.succAbove (axes 0)) ∧
      (a : ℤ) ≤ (protectedRunBox packet level k).upper (run.succAbove (axes 0)) - level := by
  have hh := packet.face k
  simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
  constructor <;> omega

theorem CenteredPositiveRunPacket.protectedRun_separated
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) : Pairwise fun k l =>
      (protectedRunBox packet level k).SeparatedBy (protectedRunBox packet level l) (guard : ℤ) := by
  intro k l hne
  let j : Fin 3 := axes 1
  have hj : j ≠ axes 0 := axes.injective.ne (by decide)
  have hface : run.succAbove j ≠ run.succAbove (axes 0) := fun he => hj (Fin.succAbove_right_injective he)
  have hk := packet.lane k j hj
  have hl := packet.lane l j hj
  let pitch : ℤ := ((a * M : ℕ) : ℤ) + (M : ℤ) + (guard : ℤ)
  have hp : 0 ≤ pitch := by dsimp only [pitch]; positivity
  have hval : k.val ≠ l.val := fun he => hne (Fin.ext he)
  refine ⟨run.succAbove j, ?_⟩
  rcases lt_or_gt_of_ne hval with h | h
  · have hn : (k.val : ℤ) + 1 ≤ l.val := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hn hp
    have hs : (packet.box k).upper (run.succAbove j) + (guard : ℤ) ≤ (packet.box l).lower (run.succAbove j) := by
      change ((k.val : ℤ) + 1) * pitch ≤ (l.val : ℤ) * pitch at hm
      change origin j + (k.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((k.val : ℤ) + 1) * pitch at hk
      change origin j + (l.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((l.val : ℤ) + 1) * pitch at hl
      omega
    exact Or.inl (by simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add] using hs)
  · have hn : (l.val : ℤ) + 1 ≤ k.val := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hn hp
    have hs : (packet.box l).upper (run.succAbove j) + (guard : ℤ) ≤ (packet.box k).lower (run.succAbove j) := by
      change ((l.val : ℤ) + 1) * pitch ≤ (k.val : ℤ) * pitch at hm
      change origin j + (k.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((k.val : ℤ) + 1) * pitch at hk
      change origin j + (l.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((l.val : ℤ) + 1) * pitch at hl
      omega
    exact Or.inr (by simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add] using hs)



end ContinuousRectangleTilings

end

/-!
# Actual routed edges in arbitrary protected private slots

A nonzero common-interval transfer is placed at its genuine transverse
coarse face. The finite charge alphabet fixes the packet bound before
positions and private indices. Both orientations preserve the original
literal run interval and the entire owner-charge vector.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

private theorem actualAdjacent_symm_private {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) : ActualCarrierOwnersAdjacent F x U E D := by
  obtain ⟨hne, u, hu, v, hv, ⟨j, hj, ht⟩, huD, hvE⟩ := h
  exact ⟨hne.symm, v, hv, u, hu, ⟨j, hj.symm, fun k hk => (ht k hk).symm⟩, hvE, huD⟩

theorem TwoAxisCondition.exists_privateRoutedEdgePalette_bound_p2mProof_48e2a89e246c {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap A slots pitch clearance guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
      (B : HalfOpenLatticeBox 4) {V : Type} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
      (T : CommonIntervalOwnerRouting F x P B run owner) (D E : V),
      T.weight D E ≠ 0 → (owner D ∈ nearbyAssignedBoxes F x A anchor) →
      (owner E ∈ nearbyAssignedBoxes F x A anchor) →
      ∀ (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)), c ∈ W → -c ∈ W →
      ∀ (L : ℕ) (hL : M ∣ L), 0 < L → B.upper run = B.lower run + (L : ℤ) →
      1 ≤ nearFactor * F.scale → a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch → ∀ slot : Fin slots,
      ∃ face : Fin 4, face ≠ run ∧
        ∃ packet : ActualProtectedPositivePacket F x P A (A + 3) (a * M) pitch clearance anchor
          slot.val (.rod face run), packet.packet.count ≤ K ∧
          (∀ k, (packet.packet.box k).lower run = B.lower run ∧
            (packet.packet.box k).upper run = B.lower run + (L : ℤ)) ∧
          (∀ k j, j ≠ run → (a : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
            (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
          (∀ k, (a : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
            (a : ℤ) ≤ (packet.packet.box k).upper face - packet.center face) ∧
          (∀ k, FitsOrientedSharedFace (owner D) (owner E) face (packet.center face) (packet.packet.box k) ∨
            FitsOrientedSharedFace (owner E) (owner D) face (packet.center face) (packet.packet.box k)) ∧
          (Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (guard : ℤ)) ∧
          ∀ H, actualCarrierVector F x P packet.region H = faceOwnerCharge (owner E) (owner D) H
            (projectedRunChargeMap P run M (fun R hR => hM R hR run) (B.lower run) L hL c) := by
  obtain ⟨K, gen⟩ := hP.exists_actualRunPalette_bound run M a hMpos ha haM hM W
  refine ⟨K, ?_⟩
  intro nf gap A slots pitch clearance guard F x anchor B V _ owner T D E hDE hDc hEc c hc hnc
    L hL hpos hend hnear hextent hbudget hpitch slot
  have hBpos : B.lower run < B.upper run := by
    rw [hend]
    exact lt_add_of_pos_right _ (by exact_mod_cast hpos)
  obtain ⟨face, hface, horient, hoverlap⟩ := T.transverse D E hDE
  obtain ⟨f, hf⟩ := Fin.exists_succAbove_eq hface
  let axes : Fin 3 ≃ Fin 3 := Equiv.swap 0 f
  have haxis : run.succAbove (axes 0) = face := by simpa only [axes, Equiv.swap_apply_left] using hf
  have hadj := T.adjacent D E hDE (B.lower run) le_rfl hBpos
  have hrange := T.interval_inside_edge_owners hBpos D E hDE
  rw [hend] at hrange
  rcases horient with h | h
  · let level := (owner D).upper face
    have hDf : (owner D).upper (run.succAbove (axes 0)) = level := by rw [haxis]
    have hEf : (owner E).lower (run.succAbove (axes 0)) = level := by rw [haxis]; exact h.symm
    have ho : ∀ j ≠ run.succAbove (axes 0), sharedFaceLower (owner D) (owner E) j < sharedFaceUpper (owner D) (owner E) j := by
      simpa only [haxis] using hoverlap
    obtain ⟨m, hm, raw, hTile, hcharge⟩ := gen F x axes (-c) hnc _ (owner D) (owner E) hadj level
      (B.lower run) L hL hnear hDf hEf ho hextent hbudget hpitch slot hrange
    let packet := raw.toActualProtectedPositivePacket F x anchor level hadj hnear hDc hEc hDf hEf ho
      hextent hbudget slot hm hpitch hrange
    have hreg : packet.region = raw.shiftedRegion level := by
      change (Finset.univ.biUnion (fun k => (protectedRunBox raw
        (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))) k).finsetCells)) = _
      simp only [actualFacePaletteBase, if_true]
      exact protectedRunBox_union raw level
    refine ⟨run.succAbove (axes 0), Fin.succAbove_ne _ _, packet, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hn := raw.normal k
      change ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
        (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))))).lower run = B.lower run ∧
        ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
          (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
            (run.succAbove (axes 0))))).upper run = B.lower run + (L : ℤ)
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm, zero_add] using hn
    · intro k j hj
      exact raw.protectedRun_transverse_width_bounds ha _ k j hj
    · intro k
      exact raw.protectedRun_face_depths _ k
    · intro k
      have room := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level (B.lower run) L
        hDf hEf ho hextent hbudget slot hrange
      exact Or.inl (raw.protected_fits _ pitch clearance slot.val (fun _ => true) hm hpitch (owner D) (owner E)
        room.negative_face room.positive_face room.negative_room room.positive_room room.literal_interval room.private_room k)
    · exact raw.protectedRun_separated _
    · intro H
      rw [hreg]
      simpa only [faceOwnerCharge, map_neg, neg_neg, add_comm] using hcharge H
  · let level := (owner E).upper face
    have hEf : (owner E).upper (run.succAbove (axes 0)) = level := by rw [haxis]
    have hDf : (owner D).lower (run.succAbove (axes 0)) = level := by rw [haxis]; exact h.symm
    have ho : ∀ j ≠ run.succAbove (axes 0), sharedFaceLower (owner E) (owner D) j < sharedFaceUpper (owner E) (owner D) j := by
      intro j hj
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hoverlap j (by rwa [← haxis])
    have hrange' : sharedFaceLower (owner E) (owner D) run ≤ B.lower run ∧
        B.lower run + (L : ℤ) ≤ sharedFaceUpper (owner E) (owner D) run := by
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hrange
    have hadj' := actualAdjacent_symm_private hadj
    obtain ⟨m, hm, raw, hTile, hcharge⟩ := gen F x axes c hc _ (owner E) (owner D) hadj' level
      (B.lower run) L hL hnear hEf hDf ho hextent hbudget hpitch slot hrange'
    let packet := raw.toActualProtectedPositivePacket F x anchor level hadj' hnear hEc hDc hEf hDf ho
      hextent hbudget slot hm hpitch hrange'
    have hreg : packet.region = raw.shiftedRegion level := by
      change (Finset.univ.biUnion (fun k => (protectedRunBox raw
        (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))) k).finsetCells)) = _
      simp only [actualFacePaletteBase, if_true]
      exact protectedRunBox_union raw level
    refine ⟨run.succAbove (axes 0), Fin.succAbove_ne _ _, packet, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hn := raw.normal k
      change ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
        (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))))).lower run = B.lower run ∧
        ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
          (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
            (run.succAbove (axes 0))))).upper run = B.lower run + (L : ℤ)
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm, zero_add] using hn
    · intro k j hj
      exact raw.protectedRun_transverse_width_bounds ha _ k j hj
    · intro k
      exact raw.protectedRun_face_depths _ k
    · intro k
      have room := actual_protectedRunFaceRoom hadj' hnear (run.succAbove (axes 0)) run level (B.lower run) L
        hEf hDf ho hextent hbudget slot hrange'
      exact Or.inr (raw.protected_fits _ pitch clearance slot.val (fun _ => true) hm hpitch (owner E) (owner D)
        room.negative_face room.positive_face room.negative_room room.positive_room room.literal_interval room.private_room k)
    · exact raw.protectedRun_separated _
    · intro H
      rw [hreg]
      exact hcharge H

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_privateRoutedEdgePalette_bound_p2mProof_48e2a89e246c := @ContinuousRectangleTilings.TwoAxisCondition.exists_privateRoutedEdgePalette_bound_p2mProof_48e2a89e246c
