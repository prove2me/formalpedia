-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:12:06.176489+00:00
-- url     : https://prove2.me/submissions/5fd1f9e4-58a8-4a62-92d7-2d7a242f2909

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_3e.hex_a3.Thm_ContinuousRectangleTilings_exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
import Theorems.hex_1a.hex_28.Thm_ContinuousRectangleTilings_ProjectedArray_PhysicalCohortArrayPattern_exists_shoulderTemplate
import Theorems.hex_8b.hex_13.Thm_ContinuousRectangleTilings_ProjectedArray_PhysicalCohortArrayPattern_exists_stretchedLiteralAtoms

/-!
# Local upper cap patterns inside a periodic cohort core

Unchanged core boxes give upper primitives directly. A supplied
cap pattern need cover only the chosen core pieces together with the
physical terminals, with the selected array footprints removed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AuxiliaryBasePrimitiveCover

variable {M width : ℕ} {U : Finset (Site 3)} {B : ℕ}



theorem box_subset (C : AuxiliaryBasePrimitiveCover M width B U) (t : Fin C.count) :
    (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm









end AuxiliaryBasePrimitiveCover

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)} (C : CohortCoreCover M width U)















end CohortCoreCover



end ContinuousRectangleTilings

end

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings





theorem stretchRegion_union (φ : Fin 3 → ℤ → ℤ) (U V : Finset (Site 3)) :
    stretchRegion φ (U ∪ V) = stretchRegion φ U ∪ stretchRegion φ V := by
  ext x
  change x ∈ (U ∪ V).biUnion _ ↔ x ∈ U.biUnion _ ∪ V.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨y, h, hp⟩ => h.elim (fun hu => Or.inl ⟨y, hu, hp⟩) (fun hv => Or.inr ⟨y, hv, hp⟩),
    fun h => h.elim (fun ⟨y, hu, hp⟩ => ⟨y, Or.inl hu, hp⟩) (fun ⟨y, hv, hp⟩ => ⟨y, Or.inr hv, hp⟩)⟩



end ContinuousRectangleTilings

end

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings



theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction





end ContinuousRectangleTilings.SingleHoleContraction

end

/-! Wide shoulders for the exact finite cohort array without altering its surrounding marked cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

/-- A whole-period shoulder has zero net charge for the auxiliary
palette, with the literal atom inside the shoulder left unchanged. -/
theorem HalfOpenLatticeBox.paletteHalo_charge_eq_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (R : HalfOpenLatticeBox 3) (w : ℕ) (hw : (period : ℕ) ∣ w)
    (hR : ∀ j, R.lower j ≤ R.upper j) :
    finiteRegionCharge Q (paletteHalo R w).finsetCells = finiteRegionCharge Q R.finsetCells := by
  let O := paletteHalo R w
  have hw0 : (w : ℤ) ≡ 0 [ZMOD (period : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hw)
  have hO (j : Fin 3) : O.lower j ≤ O.upper j := by
    change R.lower j - (w : ℤ) ≤ R.upper j + (w : ℤ)
    have h := hR j
    have h := Int.natCast_nonneg w
    omega
  have hLo (j : Fin 3) : O.lower j ≡ R.lower j [ZMOD (period : ℤ)] := by
    change R.lower j - (w : ℤ) ≡ R.lower j [ZMOD (period : ℤ)]
    simpa only [sub_zero] using (Int.ModEq.refl (R.lower j)).sub hw0
  have hHi (j : Fin 3) : O.upper j ≡ R.upper j [ZMOD (period : ℤ)] := by
    change R.upper j + (w : ℤ) ≡ R.upper j [ZMOD (period : ℤ)]
    simpa only [add_zero] using (Int.ModEq.refl (R.upper j)).add hw0
  have hLength (j : Fin 3) : Nat.ModEq (period : ℕ) (latticeBoxSideLengths O j) (latticeBoxSideLengths R j) := by
    apply Int.natCast_modEq_iff.mp
    change (((O.upper j - O.lower j).toNat : ℕ) : ℤ) ≡ (((R.upper j - R.lower j).toNat : ℕ) : ℤ) [ZMOD (period : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hO j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hR j))]
    exact (hHi j).sub (hLo j)
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three period hPeriod
    O.lower R.lower (latticeBoxSideLengths O) (latticeBoxSideLengths R) hLo hLength
  rwa [runGeometryBox_sideLengths_eq O hO, runGeometryBox_sideLengths_eq R hR] at h

/-- Enlarging all array holes by disjoint whole-period shoulders
preserves the zero-charge test of the existing native auxiliary solver. -/
theorem finiteRegionCharge_sdiff_paletteHalos_eq_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type} (I : Finset ι) (U : Finset (Site 3)) (F : ι → HalfOpenLatticeBox 3)
    (w : ℕ) (hw : (period : ℕ) ∣ w) (hF : ∀ p ∈ I, ∀ j, (F p).lower j ≤ (F p).upper j)
    (hSub : ∀ p ∈ I, (paletteHalo (F p) w).finsetCells ⊆ U)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (paletteHalo (F p) w).finsetCells)) :
    finiteRegionCharge Q (U \ I.biUnion (fun p => (paletteHalo (F p) w).finsetCells)) =
      finiteRegionCharge Q (U \ I.biUnion (fun p => (F p).finsetCells)) := by
  classical
  have hInside (p : ι) : (F p).finsetCells ⊆ (paletteHalo (F p) w).finsetCells := by
    intro x hx
    apply ((paletteHalo (F p) w).mem_finsetCells_iff x).mpr
    intro j
    have hx' := ((F p).mem_finsetCells_iff x).mp hx j
    have hw' := Int.natCast_nonneg w
    simp only [paletteHalo]
    omega
  have hFin (p : ι) (hp : p ∈ I) := (hInside p).trans (hSub p hp)
  have hPair : (I : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells) := by
    intro p hp q hq hn
    exact (hDis hp hq hn).mono (hInside p) (hInside q)
  have hCharge :
      finiteRegionCharge Q (I.biUnion (fun p => (paletteHalo (F p) w).finsetCells)) =
        finiteRegionCharge Q (I.biUnion (fun p => (F p).finsetCells)) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDis, Finset.sum_biUnion hPair]
    exact Finset.sum_congr rfl (fun p hp => HalfOpenLatticeBox.paletteHalo_charge_eq_three
      hQ period hPeriod (F p) w hw (hF p hp))
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hSub),
    finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hFin), hCharge]



end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators





end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

/-! The original wall reserve survives enlargement in the interior. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_stretch_preservingNormalProtection
    {M width bound reserve : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M width bound U) (hWidth : 0 < width)
    (A : HalfOpenLatticeBox 3) (hU : U ⊆ A.finsetCells)
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) reserve ∧
      (C.box p).NormalContactWidth A (C.normal p) reserve) :
    ∃ D : AuxiliaryBasePrimitiveCover M width bound (stretchRegion f U),
      ∀ p, (D.box p).NormalWallMargins (stretchedLatticeBox f A) (D.normal p) reserve ∧
        (D.box p).NormalContactWidth (stretchedLatticeBox f A) (D.normal p) reserve := by
  classical
  let B (p : Fin C.count) := stretchedLatticeBox f (C.box p)
  have hPositive (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hWidth).trans_le ((C.geometry p).transverseFat j hj))
  have hPrim (p : Fin C.count) : AuxiliaryPeriodicPrimitive M width (B p) (C.normal p) := by
    refine ⟨hMono _ (C.geometry p).supportPositive, ?_, ?_⟩
    · let j := C.normal p
      have h := (hPhase j ((C.box p).upper j)).sub (hPhase j ((C.box p).lower j))
      exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (C.geometry p).supportPeriod))
    · intro j hj
      exact ((C.geometry p).transverseFat j hj).trans (intervalLength_le_of_strictMono _ (hMono j) (hPositive p j).le)
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox f (C.box p)).finsetCells (stretchedLatticeBox f (C.box q)).finsetCells
    rw [← stretchRegion_box f hMono, ← stretchRegion_box f hMono]
    exact wireGridLiftCells_disjoint f hMono (C.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion f U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion f (C.box p).finsetCells) :=
        Finset.biUnion_congr rfl (fun p _ => (stretchRegion_box f hMono (C.box p)).symm)
      _ = stretchRegion f (Finset.univ.biUnion (fun p => (C.box p).finsetCells)) :=
        (stretchRegion_biUnion f _ _).symm
      _ = _ := congrArg (stretchRegion f) C.cover
  let D : AuxiliaryBasePrimitiveCover M width bound (stretchRegion f U) :=
    ⟨C.count, C.count_le, B, C.normal, hPrim, hDisjoint, hCover⟩
  refine ⟨D, fun p => ?_⟩
  let j := C.normal p
  have hEnd := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPositive p) ((C.box_subset p).trans hU) j
  obtain ⟨⟨hl, hu⟩, hw⟩ := hWall p
  constructor
  · constructor
    · exact hl.imp (congrArg (f j)) (fun h => h.trans (intervalLength_le_of_strictMono _ (hMono j) hEnd.1))
    · exact hu.imp (congrArg (f j)) (fun h => h.trans (intervalLength_le_of_strictMono _ (hMono j) hEnd.2))
  · intro hContact
    change f j ((C.box p).lower j) = f j (A.lower j) ∨
      f j ((C.box p).upper j) = f j (A.upper j) at hContact
    have hOld : (C.box p).lower j = A.lower j ∨ (C.box p).upper j = A.upper j :=
      hContact.imp (fun h => (hMono j).injective h) (fun h => (hMono j).injective h)
    exact (hw hOld).trans (intervalLength_le_of_strictMono _ (hMono j) (hPositive p j).le)

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.finiteRegionCharge_stretchRegion_exact_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (U : Finset (Site 3)) :
    finiteRegionCharge P (stretchRegion f U) = finiteRegionCharge P U := by
  have hDis : (U : Set (Site 3)).PairwiseDisjoint (fun p => (wireGridBlock f p).finsetCells) := by
    intro p _ q _ hne
    exact Finset.disjoint_left.mpr fun x hp hq =>
      Set.disjoint_left.mp (wireGridBlock_cells_disjoint f hMono hne)
        (((wireGridBlock f p).mem_finsetCells_iff x).mp hp)
        (((wireGridBlock f q).mem_finsetCells_iff x).mp hq)
  have hUnit (p : Site 3) :
      finiteRegionCharge P (wireGridBlock f p).finsetCells = finiteRegionCharge P {p} := by
    let B : HalfOpenLatticeBox 3 := ⟨p, fun j => p j + 1⟩
    let C := wireGridBlock f p
    have hB (j : Fin 3) : B.lower j ≤ B.upper j := by change p j ≤ p j + 1; omega
    have hC (j : Fin 3) : C.lower j ≤ C.upper j := (hMono j).monotone (hB j)
    have hWidth (j : Fin 3) :
        Nat.ModEq (M : ℕ) (latticeBoxSideLengths C j) (latticeBoxSideLengths B j) := by
      apply Int.natCast_modEq_iff.mp
      change (↑((C.upper j - C.lower j).toNat) : ℤ) ≡
        (↑((B.upper j - B.lower j).toNat) : ℤ) [ZMOD (M : ℤ)]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hC j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hB j))]
      exact (hPhase j (p j + 1)).sub (hPhase j (p j))
    have h := hP.finiteRegionCharge_eq_of_box_modEq_three M hM C.lower B.lower
      (latticeBoxSideLengths C) (latticeBoxSideLengths B) (fun j => hPhase j (p j)) hWidth
    rw [runGeometryBox_sideLengths_eq C hC, runGeometryBox_sideLengths_eq B hB] at h
    have hS : B.finsetCells = {p} := by
      ext q
      rw [B.mem_finsetCells_iff, Finset.mem_singleton]
      refine ⟨fun h => funext fun j => ?_, fun h => h ▸ fun j => ⟨le_rfl, by change p j < p j + 1; omega⟩⟩
      obtain ⟨hL, hR⟩ := h j
      change p j ≤ q j at hL
      change q j < p j + 1 at hR
      omega
    rwa [← hS]
  change finiteRegionCharge P (U.biUnion (fun p => (wireGridBlock f p).finsetCells)) = _
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hDis]
  exact Finset.sum_congr rfl (fun p _ => by simpa [finiteRegionCharge] using hUnit p)

end ContinuousRectangleTilings

end

/-! A finite cut atlas built directly from all literal pieces of the cap. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Include every endpoint of the regular cells, native path and input
cells, their two interface boxes, and the actual array holes. The
number of levels depends only on the number of pieces. -/
theorem exists_heterogeneousCapCuts {κ τ : Type} [Fintype κ] [Fintype τ]
    {nativeFat regularFat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart regularFat region) {input path : κ → Finset (Site 3)}
    (C : ∀ i, ExteriorFatChart nativeFat (path i)) (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
    (R S : κ → HalfOpenLatticeBox 3) (oldCount : τ → ℕ)
    (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (N arrayCount : ℕ) (hA : A.count ≤ N) (hC : ∀ i, (C i).count ≤ 7)
    (hOld : ∀ t, oldCount t ≤ arrayCount) :
    ∃ levels : Fin 3 → Finset ℤ,
      (∀ j, (levels j).card ≤ 2 * (N + 11 * Fintype.card κ + Fintype.card τ * arrayCount)) ∧
      (∀ v, UsesCuts levels (A.cell v)) ∧
      (∀ i v, UsesCuts levels ((C i).cell v)) ∧
      (∀ i v, UsesCuts levels ((F i).box v)) ∧
      (∀ i, UsesCuts levels (R i) ∧ UsesCuts levels (S i)) ∧
      ∀ t p, UsesCuts levels (old t p) := by
  classical
  let Base := Fin A.count
  let Path := Σ i, Fin (C i).count
  let Input := Σ i, Fin (F i).count
  let Old := Σ t, Fin (oldCount t)
  let Piece := Base ⊕ (Path ⊕ (Input ⊕ (κ ⊕ (κ ⊕ Old))))
  let box : Piece → HalfOpenLatticeBox 3 :=
    Sum.elim A.cell (Sum.elim (fun p : Path => (C p.1).cell p.2)
      (Sum.elim (fun p : Input => (F p.1).box p.2) (Sum.elim R (Sum.elim S (fun p : Old => old p.1 p.2)))))
  let levels (j : Fin 3) := (Finset.univ : Finset Piece).biUnion fun p => {(box p).lower j, (box p).upper j}
  have hUses (p : Piece) : UsesCuts levels (box p) := by
    intro j
    constructor <;> exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simp⟩
  have hPath : Fintype.card Path ≤ Fintype.card κ * 7 := by
    change Fintype.card (Σ i, Fin (C i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => hC i))
  have hInput : Fintype.card Input ≤ Fintype.card κ * 2 := by
    change Fintype.card (Σ i, Fin (F i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => (F i).count_le))
  have hOldCard : Fintype.card Old ≤ Fintype.card τ * arrayCount := by
    change Fintype.card (Σ t, Fin (oldCount t)) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset τ)) (fun t _ => hOld t))
  have hPieces : Fintype.card Piece ≤ N + 11 * Fintype.card κ + Fintype.card τ * arrayCount := by
    simp only [Piece, Fintype.card_sum, Base, Fintype.card_fin]
    omega
  refine ⟨levels, ?_, fun v => hUses (.inl v), fun i v => hUses (.inr (.inl ⟨i, v⟩)),
    fun i v => hUses (.inr (.inr (.inl ⟨i, v⟩))), fun i =>
      ⟨hUses (.inr (.inr (.inr (.inl i)))), hUses (.inr (.inr (.inr (.inr (.inl i)))))⟩,
    fun t p => hUses (.inr (.inr (.inr (.inr (.inr ⟨t, p⟩)))))⟩
  intro j
  calc
    _ ≤ ∑ p : Piece, ({(box p).lower j, (box p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Piece, 2 := Finset.sum_le_sum (fun p _ => Finset.card_insert_le _ _)
    _ = 2 * Fintype.card Piece := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hPieces

end ContinuousRectangleTilings

end

/-! Solve one ordinary native cohort with a genuinely late shoulder about each exact array atom. -/
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 20000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve ProjectedArray
theorem exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four_p2mProof_1a407c71fb37 {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d)
    (hcd : Nat.Coprime c d) (hTilePeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ (A : HalfOpenLatticeBox 3) {region : Finset (Site 3)}
        (G : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) region)
        {κ : Type} [Fintype κ]
        (input path : κ → Finset (Site 3))
        (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ Unit → Fin G.count)
        (front oldGap : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          (G.cell (mark (.inr ()))) a oldGap front arrayCount),
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      Function.Injective mark → G.count ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := G.cell (mark (.inl i))
        (depth : ℤ) + 2 * (reserve : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ v, EligibleBox A (G.cell v) reserve) →
      (∀ i v, EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EligibleBox A ((F i).box v) reserve) →
      (∀ i, EligibleBox A (R i) reserve ∧ EligibleBox A (S i) reserve) →
      let out := G.cell (mark (.inr ()))
      let branch := Finset.univ.biUnion (fun i => input i ∪ path i)
      let paddingGap := max oldGap (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      region ∪ branch ⊆ A.finsetCells →
      (∀ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          out a paddingGap front arrayCount,
        finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
        out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((region \ holes) ∪ branch),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
          (H.box p).NormalContactWidth A (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap M c d width hWide hc hd hcd
  refine ⟨D, hD, fun period hp hm hD' reserve hDiv => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hm hD' reserve hDiv
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount nativeCount => ?_⟩
  let arrayBound := a * (M : ℕ) + 2 * (period : ℕ)
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount arrayBound nativeCount 1
  refine ⟨regularFat, regularClear, hRFat, hRClear, fun gap depth hGN hGR hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP A region G κ _ input path C first last F R S axis side mark front oldGap X
    hRoom hMark hN hNK hC hDis hPair hFit hOmit hPos hNest hFace hSDep hSPan hGDep hTangent hCover hShared
    hGCut hCCut hFCut hRSCut out branch paddingGap span floor keep count hRoomWide hActive hZero
  let native := nativeFat + 2 * reserve
  let regular := regularFat + 2 * reserve
  have hNative : (0 : ℤ) < (nativeFat : ℤ) + 2 * (reserve : ℤ) := by positivity
  have hRegular : (0 : ℤ) < (regularFat : ℤ) + 2 * (reserve : ℤ) := by positivity
  have hMinA : 0 < a := hMin.trans_le ha
  obtain ⟨L, hL, hG, hC', hF, hRS, _⟩ :=
    exists_heterogeneousCapCuts G C first F R S (fun _ : Unit => 0) (fun _ p => Fin.elim0 p)
      N 0 hN hC (fun _ => le_rfl)
  let levels (j : Fin 3) := insert (A.lower j) (insert (A.upper j) (L j))
  have hLevels (j : Fin 3) : (levels j).card ≤ count := by
    dsimp only [levels, count]
    have h := hL j
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans
      (by have hK := Nat.mul_le_mul_left 11 hNK; omega))
  have hLevel (j : Fin 3) : L j ⊆ levels j :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hB0 : UsesCuts levels A := fun j => ⟨Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hChangeLevel {B : HalfOpenLatticeBox 3} (hB : UsesCuts L B) : UsesCuts levels B :=
    fun j => ⟨hLevel j (hB j).1, hLevel j (hB j).2⟩
  have hG0 (p : Fin G.count) := hChangeLevel (hG p)
  have hC0 (i : κ) (p : Fin (C i).count) := hChangeLevel (hC' i p)
  have hF0 (i : κ) (p : Fin (F i).count) := hChangeLevel (hF i p)
  have hR0 (i : κ) := hChangeLevel (hRS i).1
  have hS0 (i : κ) := hChangeLevel (hRS i).2
  have hSmallDefault : regularClear + 2 * reserve + 2 * (period : ℕ) + 1 ≤ paddingGap := le_max_right _ _
  have hDefault : (regularClear : ℤ) + 2 * (reserve : ℤ) + 2 * (period : ℤ) + 1 ≤ (paddingGap : ℤ) := by
    exact_mod_cast hSmallDefault
  have hGap : 2 * (period : ℕ) < paddingGap := by omega
  have hModM := hMod.of_dvd hm
  obtain ⟨lo, hi, E, f, Z, _, hMono, hPhase, hRecover, hEdge, hSelected, hShoulder⟩ :=
    X.exists_shoulderTemplate hTilePeriod hModM hMinA out levels count floor paddingGap W period
      hLevels hGap hW hWP hRoomWide
  let small (B : HalfOpenLatticeBox 3) := compressCutBox E B
  let compact := small (⟨lo, hi⟩ : HalfOpenLatticeBox 3)
  have hNewS {B : HalfOpenLatticeBox 3} (hB : UsesCuts levels B) :
      UsesCuts (fun j => insert (lo j) (insert (hi j) (levels j))) B :=
    fun j => ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB j).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB j).2)⟩
  have hReadBox (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) :
      stretchedLatticeBox f (small B) = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact hRecover j _ (hB j).1
    · exact hRecover j _ (hB j).2
  have hOutRoom : (stretchedLatticeBox f compact).IsNestedIn out := by
    intro j
    change out.lower j ≤ f j (compact.lower j) ∧
      f j (compact.lower j) ≤ f j (compact.upper j) ∧ f j (compact.upper j) ≤ out.upper j
    rw [(hEdge j).1, (hEdge j).2]
    exact ⟨(hSelected j).1, (hSelected j).2.1.le, (hSelected j).2.2⟩
  have hPhaseM (j : Fin 3) (x : ℤ) : f j x ≡ x [ZMOD (M : ℤ)] :=
    (hPhase j x).of_dvd (Int.natCast_dvd_natCast.mpr hm)
  obtain ⟨Y, hYN, hYA⟩ := Z.exists_stretchedLiteralAtoms hModM f hMono hPhaseM hOutRoom
    (fun p j => (hShoulder p j).1)
  let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
  let collar (p : Fin Y.count) := paletteHalo (atom p) W
  let little (p : Fin Y.count) := arrayFootprint movie (Z.array (Fin.cast hYN p)) a
  let hole (p : Fin Y.count) := paletteHalo (little p) (period : ℕ)
  have hHole (p : Fin Y.count) : stretchedLatticeBox f (hole p) = collar p := by
    change stretchedLatticeBox f (hole p) = paletteHalo (atom p) W
    rw [show atom p = stretchedLatticeBox f (little p) from hYA p]
    change stretchedLatticeBox f (paletteHalo (little p) (period : ℕ)) =
      paletteHalo (stretchedLatticeBox f (little p)) W
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact (hShoulder (Fin.cast hYN p) j).2.1
    · exact (hShoulder (Fin.cast hYN p) j).2.2
  have hLittle (p : Fin Y.count) (j : Fin 3) : (little p).lower j < (little p).upper j := by
    apply sub_pos.mp
    dsimp only [little]
    rw [arrayFootprint_width]
    exact Int.natCast_pos.mpr (Nat.mul_pos hMinA (deleteAxisBox movie (Z.array (Fin.cast hYN p)).tile.val j).pos)
  have hSmallSep (p q : Fin Y.count) (hne : p ≠ q) :
      (hole p).SeparatedBy (hole q) ((regularClear : ℤ) + 2 * (reserve : ℤ)) := by
    have ht : Fin.cast hYN p ≠ Fin.cast hYN q := fun he => hne (Fin.cast_injective _ he)
    obtain ⟨j, h | h⟩ := Z.separated (Fin.cast hYN p) (Fin.cast hYN q) ht
    · change (little p).upper j + (paddingGap : ℤ) ≤ (little q).lower j at h
      refine ⟨j, Or.inl ?_⟩
      change (little p).upper j + (period : ℤ) + ((regularClear : ℤ) + 2 * (reserve : ℤ)) ≤
        (little q).lower j - (period : ℤ)
      omega
    · change (little q).upper j + (paddingGap : ℤ) ≤ (little p).lower j at h
      refine ⟨j, Or.inr ?_⟩
      change (little q).upper j + (period : ℤ) + ((regularClear : ℤ) + 2 * (reserve : ℤ)) ≤
        (little p).lower j - (period : ℤ)
      omega
  have hSmallPair : Pairwise fun p q => Disjoint (hole p).finsetCells (hole q).finsetCells :=
    fun _ _ h => (hSmallSep _ _ h).disjoint_finsetCells (by positivity)
  have hBigPair : Pairwise fun p q => Disjoint (collar p).finsetCells (collar q).finsetCells := by
    intro p q hne
    rw [← hHole p, ← hHole q, ← stretchRegion_box f hMono, ← stretchRegion_box f hMono]
    exact wireGridLiftCells_disjoint f hMono (hSmallPair hne)
  have hSmallMargin (p : Fin Y.count) (j : Fin 3) :
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (hole p).lower j - compact.lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ compact.upper j - (hole p).upper j := by
    have hz := Z.clearance (Fin.cast hYN p) j
    change compact.lower j + (paddingGap : ℤ) ≤ (little p).lower j ∧
      (little p).upper j + (paddingGap : ℤ) ≤ compact.upper j at hz
    change (regularClear : ℤ) + 2 * (reserve : ℤ) ≤
      (little p).lower j - (period : ℤ) - compact.lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ compact.upper j - ((little p).upper j + (period : ℤ))
    have := Int.natCast_nonneg (period : ℕ)
    exact ⟨by omega, by omega⟩
  have hSmallNest : compact.IsNestedIn (small out) := by
    exact compressCutBox_nested E
      (fun j => ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
      (hNewS (hG0 _)) (fun j => ⟨(hSelected j).1, (hSelected j).2.1.le, (hSelected j).2.2⟩)
  have hHoleO (p : Fin Y.count) (j : Fin 3) : (hole p).lower j < (hole p).upper j := by
    have hp := hLittle p j
    have hn := Int.natCast_nonneg (period : ℕ)
    change (little p).lower j - (period : ℤ) < (little p).upper j + (period : ℤ)
    omega
  have hHoleN (p : Fin Y.count) : (hole p).IsNestedIn compact := by
    intro j
    have hp := hSmallMargin p j
    have hn := hHoleO p j
    have hr := Int.natCast_nonneg reserve
    have hg := Int.natCast_nonneg regularClear
    exact ⟨by omega, hn.le, by omega⟩
  have hBigNest (p : Fin Y.count) : (collar p).IsNestedIn out := by
    rw [← hHole]
    exact fun j => ⟨(hOutRoom j).1.trans ((hMono j).monotone (hHoleN p j).1),
      (hMono j).monotone (hHoleN p j).2.1,
      ((hMono j).monotone (hHoleN p j).2.2).trans (hOutRoom j).2.2⟩
  have hBigHoleEq : stretchRegion f (Finset.univ.biUnion fun p => (hole p).finsetCells) =
      Finset.univ.biUnion (fun p => (collar p).finsetCells) := by
    rw [stretchRegion_biUnion]
    exact Finset.biUnion_congr rfl fun p _ => by rw [stretchRegion_box f hMono, hHole]
  let base := Finset.univ.biUnion fun v => (small (G.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (small ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (small ((C i).cell v)).finsetCells
  have hFloor (x : ℕ) (hx : x ≤ floor) : (x : ℤ) ≤ keep := Int.ofNat_le.mpr (hx.trans (le_max_left _ _))
  have hNKeep : (nativeFat : ℤ) + 2 * (reserve : ℤ) ≤ keep := by
    have h := hFloor native (by dsimp only [native, floor]; omega)
    simpa only [native, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hRKeep : (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ keep := by
    have h := hFloor regular (by dsimp only [regular, floor]; omega)
    simpa only [regular, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  let G' : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) base :=
    G.compressCuts E hRegular hRKeep (fun v => hNewS (hG0 v))
  let C' (i : κ) : ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (run i) :=
    (C i).compressCuts E hNative hNKeep (fun v => hNewS (hC0 i v))
  let F' (i : κ) : CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (inp i) ((C' i).cell (first i)) :=
    (F i).compressCuts E hNative hNKeep (fun v => hNewS (hF0 i v)) (hNewS (hC0 i (first i)))
  have hRead {I : Type} [Fintype I] (B : I → HalfOpenLatticeBox 3) (hB : ∀ i, UsesCuts levels (B i)) :
      stretchRegion f (Finset.univ.biUnion fun i => (small (B i)).finsetCells) =
        Finset.univ.biUnion fun i => (B i).finsetCells := by
    rw [stretchRegion_biUnion]
    exact Finset.biUnion_congr rfl fun i _ => by rw [stretchRegion_box f hMono, hReadBox _ (hB i)]
  have hBase : stretchRegion f base = region := (hRead G.cell hG0).trans G.cover
  have hInp (i : κ) : stretchRegion f (inp i) = input i := (hRead (F i).box (hF0 i)).trans (F i).union_eq
  have hRun (i : κ) : stretchRegion f (run i) = path i := (hRead (C i).cell (hC0 i)).trans (C i).cover
  have hBranch (i : κ) : stretchRegion f (inp i ∪ run i) = input i ∪ path i := by rw [stretchRegion_union, hInp, hRun]
  have hR (i : κ) : stretchRegion f (small (R i)).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box f hMono, hReadBox _ (hR0 i)]
  have hNewDis (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hInp, hRun]
    exact hDis i
  have hNewPair : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hn
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hBranch, hBranch]
    exact hPair hn
  have hNewFit (i : κ) : inp i ∪ run i ⊆ (small (R i)).finsetCells := by
    apply (stretchRegion_subset_iff f hMono _ _).mp
    rw [hBranch, hR]
    exact hFit i
  have hNewOmit (i : κ) : Disjoint base (small (R i)).finsetCells := by
    apply (stretchRegion_disjoint_iff f hMono _ _).mp
    rw [hBase, hR]
    exact hOmit i
  have hKeepRoom : (2 * (reserve : ℤ) + 1) ≤ keep := by
    have h := hFloor (2 * reserve + 1) (by dsimp only [floor]; omega)
    exact_mod_cast h
  have hDistance (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (w : ℤ)
      (hn : 0 ≤ w) (hkeep : w ≤ keep) (h : w ≤ y - x) :
      w ≤ (E j).compressed y - (E j).compressed x := by
    apply (le_min hkeep h).trans
    exact ((E j).distances x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)) (by omega)).1
  have hSmallRoom (j : Fin 3) : (small A).lower j + 2 * (reserve : ℤ) < (small A).upper j := by
    have h := hDistance j _ _ (hB0 j).1 (hB0 j).2 (2 * (reserve : ℤ) + 1) (by positivity) hKeepRoom (by have := hRoom j; omega)
    change (small A).lower j + 2 * (reserve : ℤ) < (small A).upper j
    change 2 * (reserve : ℤ) + 1 ≤ (small A).upper j - (small A).lower j at h
    omega
  have hSmallEligible (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) (hE : EligibleBox A B reserve) :
      EligibleBox (small A) (small B) reserve := by
    intro j
    have smallCut (x : ℤ) (hx : x ∈ levels j) (hCut : EligibleCut (A.lower j) (A.upper j) reserve x) :
        EligibleCut ((small A).lower j) ((small A).upper j) reserve ((E j).compressed x) := by
      rcases hCut with h | h | ⟨hl, hu⟩
      · exact Or.inl (congrArg (E j).compressed h)
      · exact Or.inr (Or.inl (congrArg (E j).compressed h))
      · have hK : (reserve : ℤ) + 1 ≤ keep := by
          have hn := Int.natCast_nonneg reserve
          omega
        have hl' := hDistance j _ _ (hB0 j).1 hx ((reserve : ℤ) + 1) (by positivity) hK (by omega)
        have hu' := hDistance j _ _ hx (hB0 j).2 ((reserve : ℤ) + 1) (by positivity) hK (by omega)
        apply Or.inr
        apply Or.inr
        change (E j).compressed (A.lower j) + (reserve : ℤ) < (E j).compressed x ∧
          (E j).compressed x < (E j).compressed (A.upper j) - (reserve : ℤ)
        exact ⟨by omega, by omega⟩
    exact ⟨smallCut _ (hB j).1 (hE j).1, smallCut _ (hB j).2 (hE j).2⟩
  have hWidth (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) (j : Fin 3) (w : ℤ)
      (hn : 0 ≤ w) (hK : w ≤ keep) (hW : w ≤ B.upper j - B.lower j) :
      w ≤ (small B).upper j - (small B).lower j := hDistance j _ _ (hB j).1 (hB j).2 w hn hK hW
  have hCompLe (j : Fin 3) {x y : ℤ} (hx : x ∈ levels j) (hy : y ∈ levels j) (hle : x ≤ y) :
      (E j).compressed x ≤ (E j).compressed y :=
    ((E j).compressed_le_iff (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))).mpr hle
  have hArrayMargin (p : Fin Y.count) (j : Fin 3) :
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (hole p).lower j - (small out).lower j ∧
      (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (small out).upper j - (hole p).upper j := by
    obtain ⟨hL, _, hU⟩ := hSmallNest j
    have h := hSmallMargin p j
    exact ⟨by omega, by omega⟩
  have hRoomIn (j : Fin 3) : (small A).lower j ≤ (small out).lower j ∧ (small out).upper j ≤ (small A).upper j := by
    have hOutPos (k : Fin 3) : out.lower k < out.upper k := sub_pos.mp (hRegular.trans_le (G.width (mark (.inr ())) k))
    have horig := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hOutPos
      ((G.cell_subset (mark (.inr ()))).trans (Finset.subset_union_left.trans hActive)) j
    exact ⟨hCompLe j (hB0 j).1 (hG0 _ j).1 horig.1, hCompLe j (hG0 _ j).2 (hB0 j).2 horig.2⟩
  have hOldInset (p : Fin Y.count) (j : Fin 3) :
      ((small A).lower j + (reserve : ℤ) < (hole p).lower j ∧ (hole p).lower j < (small A).upper j - (reserve : ℤ)) ∧
      ((small A).lower j + (reserve : ℤ) < (hole p).upper j ∧ (hole p).upper j < (small A).upper j - (reserve : ℤ)) := by
    have h := hArrayMargin p j
    have hA := hRoomIn j
    have hp := hHoleO p j
    have hr := Int.natCast_nonneg reserve
    have hg := Int.natCast_pos.mpr hRClear
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hSize (p : Fin Y.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole p).upper j - (hole p).lower j ∧
        (hole p).upper j - (hole p).lower j ≤ (arrayBound : ℤ) := by
    let tile := (Z.array (Fin.cast hYN p)).tile
    let n := (tile.val (movie.succAbove j) : ℕ)
    have hn : 1 ≤ n := (tile.val (movie.succAbove j)).pos
    have hm' : n ≤ (M : ℕ) := Nat.le_of_dvd M.pos (hTilePeriod _ tile.property _)
    have hi := Int.ofNat_le.mpr ((ha.trans (Nat.le_mul_of_pos_right a hn)).trans (Nat.le_add_right (a * n) (2 * period)))
    have hB := Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left a hm') (2 * period))
    have eq := arrayFootprint_width movie (Z.array (Fin.cast hYN p)) a j
    change (little p).upper j - (little p).lower j = ((a * n : ℕ) : ℤ) at eq
    have hw : (hole p).upper j - (hole p).lower j = ((a * n + 2 * period : ℕ) : ℤ) := by
      change (little p).upper j + (period : ℤ) - ((little p).lower j - (period : ℤ)) = _
      push_cast
      omega
    rw [hw]
    exact ⟨hi, hB⟩
  let holes := Finset.univ.biUnion fun p => (hole p).finsetCells
  let actualHoles := Finset.univ.biUnion fun p => (collar p).finsetCells
  let smallActive := (base \ holes) ∪ Finset.univ.biUnion fun i => inp i ∪ run i
  let active := (region \ actualHoles) ∪ branch
  have hActiveEq : stretchRegion f smallActive = active := by
    change stretchRegion f ((base \ holes) ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)) = _
    rw [stretchRegion_union, stretchRegion_sdiff f hMono, hBase, hBigHoleEq, stretchRegion_biUnion]
    exact congrArg (fun U => (region \ actualHoles) ∪ U)
      (Finset.biUnion_congr rfl fun i _ => hBranch i)
  have hActualSubset : active ⊆ A.finsetCells := (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl).trans hActive
  have hSmallSubset : smallActive ⊆ (small A).finsetCells := by
    apply (stretchRegion_subset_iff f hMono _ _).mp
    rw [hActiveEq, stretchRegion_box f hMono, hReadBox A hB0]
    exact hActualSubset
  have hAux := auxiliaryBarPalette_twoAxisCondition M c d hcd
  have hActualZero : finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 := by
    have hDisRegion : Disjoint region branch := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (hOmit i) hx (hFit i hy)
    have hOrd (p : Fin Y.count) (j : Fin 3) : (atom p).lower j ≤ (atom p).upper j := by
      rw [show atom p = stretchedLatticeBox f (little p) from hYA p]
      exact (hMono j).monotone (hLittle p j).le
    have hCharge := finiteRegionCharge_sdiff_paletteHalos_eq_three hAux period hp Finset.univ region atom W hWP
      (fun p _ => hOrd p) (fun p _ => (hBigNest p).finsetCells_subset.trans (G.cell_subset _))
      (fun _ _ _ _ hn => hBigPair hn)
    change finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ actualHoles) ∪ branch) = 0
    rw [finiteRegionCharge_union _ _ _ (hDisRegion.mono_left Finset.sdiff_subset), hCharge,
      ← finiteRegionCharge_union _ _ _ (hDisRegion.mono_left Finset.sdiff_subset)]
    exact hZero Y
  have hSmallZero : finiteRegionCharge (auxiliaryBarPalette M c d) smallActive = 0 := by
    rw [← hAux.finiteRegionCharge_stretchRegion_exact_three period hp f hMono hPhase, hActiveEq, hActualZero]
  have hDepthKeep : ((depth + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    hFloor _ (by dsimp only [floor]; omega)
  have hSDepthKeep : ((a * period + gap + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    (Int.ofNat_le.mpr (Nat.add_le_add_right hDepth _)).trans hDepthKeep
  have hSpanKeep : ((span + 2 * reserve : ℕ) : ℤ) ≤ keep :=
    hFloor _ (by dsimp only [floor]; omega)
  let solverActive := (base \ (Finset.univ : Finset Unit).biUnion
    (fun _ => Finset.univ.biUnion (fun p => (hole p).finsetCells))) ∪
      Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hDomain : solverActive = smallActive := by simp only [solverActive, Finset.univ_unique, Finset.singleton_biUnion]; rfl
  have hSolverSub : solverActive ⊆ (small A).finsetCells := hDomain.symm ▸ hSmallSubset
  have hSolverZero : finiteRegionCharge (auxiliaryBarPalette M c d) solverActive = 0 := hDomain.symm ▸ hSmallZero
  have hSolverRead : stretchRegion f solverActive = active := hDomain.symm ▸ hActiveEq
  obtain ⟨K0, hKWall⟩ := solve (small A) G' inp run C' first last F' (small ∘ R) (small ∘ S)
    axis side mark (fun _ => Y.count) (fun _ => hole) hSmallRoom hMark hN hNK (by simp) hC hNewDis hNewPair
    hNewFit hNewOmit
    (by
      intro i j
      have h := hWidth _ (hR0 i) j 1 (by decide) (hFloor 1 (by dsimp only [floor]; omega)) (by have := hPos i j; omega)
      change (small (R i)).lower j < (small (R i)).upper j
      omega)
    (by
      intro i
      exact ⟨compressCutBox_nested E (hNewS (hC0 i (last i))) (hNewS (hR0 i)) (hNest i).1,
        compressCutBox_nested E (hNewS (hS0 i)) (hNewS (hC0 i (last i))) (hNest i).2⟩)
    (by
      intro i
      have h := hFace i
      cases hi : side i <;> simp only [hi, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact congrArg (E (axis i)).compressed h)
    (by
      intro i
      have hk : ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hSDepthKeep
      exact hWidth _ (hS0 i) _ _ (by positivity) hk (hSDep i))
    (by
      intro i j hj
      have hk : (span : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hSpanKeep
      have h := hWidth (S i) (hS0 i) j ((span : ℤ) + 2 * (reserve : ℤ)) (by positivity) hk
      simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h (by
        simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hSPan i j hj))
    (by
      intro i
      have hk : (depth : ℤ) + 2 * (reserve : ℤ) ≤ keep := by exact_mod_cast hDepthKeep
      exact hWidth _ (hG0 _) _ _ (by positivity) hk (hGDep i))
    (by
      intro i B j hj
      exact ⟨hCompLe j (hG0 _ j).1 (hS0 _ j).1 (hTangent i j hj).1, hCompLe j (hS0 _ j).2 (hG0 _ j).2 (hTangent i j hj).2⟩)
    (by
      intro i B j hj
      exact ⟨hCompLe j (hR0 _ j).1 (hG0 _ j).1 (hCover i j hj).1, hCompLe j (hG0 _ j).2 (hR0 _ j).2 (hCover i j hj).2⟩)
    (by
      intro i
      have h := hShared i
      cases hi : side i <;> simp only [hi, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact congrArg (E (axis i)).compressed h)
    (fun _ => Y.count_le) (fun _ => hSize)
    (fun _ => hArrayMargin) (fun _ _ _ => hSmallSep _ _) (fun v => hSmallEligible _ (hG0 v) (hGCut v))
    (fun i v => hSmallEligible _ (hC0 i v) (hCCut i v)) (fun i v => hSmallEligible _ (hF0 i v) (hFCut i v))
    (fun i => ⟨hSmallEligible _ (hR0 i) (hRSCut i).1, hSmallEligible _ (hS0 i) (hRSCut i).2⟩)
    (fun _ => hOldInset) hSolverSub hSolverZero
  obtain ⟨result, hResult⟩ := K0.exists_stretch_preservingNormalProtection hWide (small A) hSolverSub
      f hMono hPhaseM hKWall
  rw [hReadBox A hB0] at hResult
  exact ⟨Y, result.castRegion hSolverRead, hBigNest, hBigPair, hResult⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four_p2mProof_1a407c71fb37 := @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four_p2mProof_1a407c71fb37
