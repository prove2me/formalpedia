-- Prove2me | solution 1 for ContinuousRectangleTilings.StationaryColumnCollar.exists_rawStationaryCapCollar_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:41:34.974557+00:00
-- url     : https://prove2.me/submissions/5b3f97cb-076e-4b39-956d-07ae146fe645

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_bb.hex_0f.Def_RectangleTilingsFatOuterCapPalette
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_f6.hex_67.Thm_ContinuousRectangleTilings_StationaryColumnCollar_exists_stationaryCollar_faceBaselines

/-! Prepare the full stationary collar before choosing ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

open ProjectedArray

theorem exists_rawStationaryCapCollar_four_p2mProof_0fcb587beb6e {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ a.2 - a.1 = W) →
      (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      (M : ℤ) ∣ W → cutoff ≤ height →
      let faces := availableFaces outer inner
      let shell := outer.finsetCells \ inner.finsetCells
      ∃ (selected : Fin 3 → Bool) (base : ↥faces → Site 3) (direct : Finset (Site 3)),
        let patch (f : ↥faces) := facePatch outer inner selected f.val
        let faceCells := Finset.univ.biUnion fun f => (patch f).finsetCells
        faces.card ≤ 6 ∧
        (∀ f, let n := f.val.1
          (patch f).lower n < (patch f).upper n ∧
          (M : ℤ) ∣ (patch f).upper n - (patch f).lower n ∧
          (∀ j ≠ n, (patch f).lower j + radius ≤ base f j ∧ base f j + radius < (patch f).upper j ∧
            (M : ℤ) ∣ base f j - (patch f).lower j) ∧
          ∀ Q : HalfOpenLatticeBox 3,
            (∀ j ≠ n, base f j ≤ Q.lower j ∧ Q.upper j ≤ base f j + radius) →
            Q.SeparatedBy inner space) ∧
        Pairwise (fun f g => Disjoint (patch f).finsetCells (patch g).finsetCells) ∧
        Disjoint faceCells direct ∧ faceCells ∪ direct = shell ∧
        FiniteRegionTiling P (extrudedRegion movie start height direct) ∧
        finiteRegionCharge (periodPalette M) shell = 0 := by
  classical
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvailable hSpace hWide hW hPeriod hHeight
    faces shell
  choose selected hSelected using hAvailable
  let patch (f : Fin 3 × Bool) := facePatch outer inner selected f
  let U := unassignedCells outer inner selected
  let Cbox (c : Fin 3 → Option Bool) := annularGridCell outer inner c
  let fullOther (c : Fin 3 → Option Bool) := extrudedRegion movie start height (Cbox c).finsetCells
  let direct := U.biUnion fun c => (Cbox c).finsetCells
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hInnerPos (j : Fin 3) : inner.lower j < inner.upper j := by
    have h := hInner j
    omega
  have hLay := collar_partition hNested hInnerPos selected hSelected
  have hRaw (f : ↥faces) := exists_stationaryCollar_faceBaselines M outer inner selected f.val
    radius space W hR hSpace hInner hGap hSelected f.property hWide hPeriod
  have hN (f : ↥faces) := And.intro (hRaw f).1 (hRaw f).2.1
  have hData (f : ↥faces) := (hRaw f).2.2
  choose base hBase using hData
  have hFaceCells : (Finset.univ : Finset ↥faces).biUnion (fun f => (patch f.val).finsetCells) =
      faces.biUnion (fun f => (patch f).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨f, _, hu⟩
      exact ⟨f.val, f.property, hu⟩
    · rintro ⟨f, hf, hu⟩
      exact ⟨⟨f, hf⟩, Finset.mem_univ _, hu⟩
  have hPair : Pairwise (fun f g : ↥faces => Disjoint (patch f.val).finsetCells (patch g.val).finsetCells) := by
    intro f g hne
    exact hLay.1 f.property g.property (fun h => hne (Subtype.ext h))

  have hLowerSupport (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) (hj : c j ≠ none) :
      (Cbox c).upper j - (Cbox c).lower j = (W : ℤ) := by
    have hv := ((mem_annularGridChoices _ _ _).mp ((Finset.mem_sdiff.mp hc).1)).1 j
    cases hCode : c j with
    | none => exact (hj hCode).elim
    | some b =>
      have hw := hGap j b
      change (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1 = _
      rw [hCode]
      exact hw.resolve_left (by
        change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2 at hv
        rw [hCode] at hv
        omega)
  have hOtherWidth (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) :
      (cutoff : ℤ) ≤ (Cbox c).upper j - (Cbox c).lower j := by
    cases hCode : c j with
    | none => simpa [Cbox, annularGridCell, hCode, annularGridInterval] using hCut j
    | some b =>
      rw [hLowerSupport c hc j (by simp [hCode])]
      exact hW
  have hDOther (c : Fin 3 → Option Bool) (hc : c ∈ U) : FiniteRegionTiling P (fullOther c) := by
    obtain ⟨i, j, hij, hi, hj⟩ := unassignedCell_two_directions hc
    rw [show fullOther c = extrudedRegion movie start height (Cbox c).finsetCells from rfl, extrudedRegion_box]
    apply fill _ ?_ ⟨movie.succAbove i, movie.succAbove j, (by exact fun h => hij (Fin.succAbove_right_injective h)), ?_, ?_⟩
    · intro k
      obtain rfl | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
      · rw [extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
        exact Int.ofNat_le.mpr hHeight
      · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
        exact hOtherWidth c hc t
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, hLowerSupport c hc i hi]
      exact hPeriod
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, hLowerSupport c hc j hj]
      exact hPeriod
  have hDirect : FiniteRegionTiling P (extrudedRegion movie start height direct) := by
    change FiniteRegionTiling P (extrudedRegion movie start height (U.biUnion fun c => (Cbox c).finsetCells))
    rw [extrudedRegion_biUnion]
    exact FiniteRegionTiling.biUnion U fullOther
      (fun _ hc _ hd hne => extrudedRegion_disjoint _ _ _ (hLay.2.1 hc hd hne)) hDOther
  have charge (B : HalfOpenLatticeBox 3) (j : Fin 3) (hP : (M : ℤ) ∣ B.upper j - B.lower j) :
      finiteRegionCharge (periodPalette M) B.finsetCells = 0 := by
    by_cases hO : ∀ j, B.lower j ≤ B.upper j
    · exact (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
        (periodPalette_side_dvd M) B hO j hP
    · push Not at hO
      obtain ⟨k, hk⟩ := hO
      have he : B.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hp := (B.mem_finsetCells_iff u).mp hu k
        omega
      simp [he, finiteRegionCharge]
  have hFZero : finiteRegionCharge (periodPalette M) (faces.biUnion fun f => (patch f).finsetCells) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hLay.1]
    apply Finset.sum_eq_zero
    intro f hf
    exact charge (patch f) f.1 (hN ⟨f, hf⟩).2
  have hDZero : finiteRegionCharge (periodPalette M) direct = 0 := by
    unfold finiteRegionCharge direct
    rw [Finset.sum_biUnion hLay.2.1]
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨i, _, _, hi, _⟩ := unassignedCell_two_directions hc
    apply charge (Cbox c) i
    rw [hLowerSupport c hc i hi]
    exact hPeriod
  refine ⟨selected, base, direct, availableFaces_card_le _ _, ?_, hPair, ?_, ?_, hDirect, ?_⟩
  · intro f
    exact ⟨(hN f).1, (hN f).2, (hBase f).1, (hBase f).2⟩
  · rw [hFaceCells]
    exact hLay.2.2.1
  · rw [hFaceCells]
    exact hLay.2.2.2
  · change finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0
    rw [← hLay.2.2.2, finiteRegionCharge_union _ _ _ hLay.2.2.1, hFZero, hDZero, add_zero]

end ContinuousRectangleTilings.StationaryColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StationaryColumnCollar.exists_rawStationaryCapCollar_four_p2mProof_0fcb587beb6e := @ContinuousRectangleTilings.StationaryColumnCollar.exists_rawStationaryCapCollar_four_p2mProof_0fcb587beb6e
