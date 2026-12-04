-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryFamily_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:54:56.580762+00:00
-- url     : https://prove2.me/submissions/0cb53a9e-b354-48a2-9a20-cd8e4ba25375

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Theorems.hex_6d.hex_aa.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_fixedMeshStationaryRod_four

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Restore selected parts of positively filled long physical wrappers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.biUnion_relative {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (I : Finset ι) (outer inner : ι → Finset (Site d))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, inner p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ inner p)) :
    FiniteRegionTiling P (I.biUnion outer \ I.biUnion inner) := by
  have hExact : I.biUnion (fun p => outer p \ inner p) = I.biUnion outer \ I.biUnion inner := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hv, hn⟩
      refine ⟨⟨p, hp, hv⟩, ?_⟩
      rintro ⟨q, hq, hu⟩
      by_cases h : p = q
      · subst q
        exact hn hu
      · exact Finset.disjoint_left.mp (hOuter hp hq h) hv (hSub q hq hu)
    · rintro ⟨⟨p, hp, hv⟩, hn⟩
      exact ⟨p, hp, hv, fun h => hn ⟨p, hp, h⟩⟩
  rw [← hExact]
  exact FiniteRegionTiling.biUnion I _ (fun _ hp _ hq hn =>
    (hOuter hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset) hTile

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}





end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

end

/-! The actual finite common grid contains the two literal walls and
all fixed-phase lines at distance at least one mesh from them. It is
available before any rib is rounded and also when there are no ribs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem wallTrimmedGridCuts_walls (lo hi phase : ℤ) (mesh : ℕ) :
    lo ∈ wallTrimmedGridCuts lo hi phase mesh ∧ hi ∈ wallTrimmedGridCuts lo hi phase mesh :=
  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩







end ContinuousRectangleTilings

end

/-! The rounded rods use the same fixed cut sets as the endpoint-window charts. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_mem_of_interior (lo hi phase z : ℤ) (mesh : ℕ)
    (hPhase : z ≡ phase [ZMOD (mesh : ℤ)]) (hl : (mesh : ℤ) ≤ z - lo) (hu : (mesh : ℤ) ≤ hi - z) :
    z ∈ wallTrimmedGridCuts lo hi phase mesh := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPhase⟩

theorem fixedMeshRod_grid_readback (A R E : HalfOpenLatticeBox 3) (target : Fin 3)
    (phase : Site 3) (mesh : ℕ)
    (hGrid : ∀ j ≠ target,
      (if R.lower j = A.lower j then E.lower j = A.lower j
        else E.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ E.lower j - A.lower j ∧
          (mesh : ℤ) ≤ A.upper j - E.lower j) ∧
      (if R.upper j = A.upper j then E.upper j = A.upper j
        else E.upper j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - E.upper j ∧
          (mesh : ℤ) ≤ E.upper j - A.lower j)) :
    ∀ j ≠ target,
      E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
      E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh := by
  intro j hj
  obtain ⟨hl, hu⟩ := hGrid j hj
  obtain ⟨hwL, hwU⟩ := wallTrimmedGridCuts_walls (A.lower j) (A.upper j) (phase j) mesh
  constructor
  · split_ifs at hl with h
    · rwa [hl]
    · exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl.1 hl.2.1 hl.2.2
  · split_ifs at hu with h
    · rwa [hu]
    · exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu.1 hu.2.2 hu.2.1

end ContinuousRectangleTilings

/-! Simultaneously round the actual stationary footprints for one fixed slice mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The clearance lost to rounding is fixed before the number of rods.
The positive shell restores the union of original literal rods, rather
than a modification or abbreviation of their individual footprints. -/
theorem TwoAxisCondition.exists_uniform_fixedMeshStationaryFamily_four_p2mProof_e567b18684b3 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A source destination : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound gap targetGap nativeGap : ℕ),
    let growth := C + 2 * mesh
    ∀ {ι κ : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (own helper : ι → Fin 3)
      (J : Finset κ) (native : κ → HalfOpenLatticeBox 3),
    C ≤ height → (M : ℕ) ∣ height →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (R p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (R p).upper j - (R p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (R p).upper (own p) - (R p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ target ∧
      A.lower (helper p) < (R p).lower (helper p) ∧ (R p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ target, A.lower j < (R p).lower j ∨ (R p).upper j < A.upper j) →
    (∀ p ∈ I, ∀ j ≠ target,
      ((R p).lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower j - A.lower j) ∧
      ((R p).upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - (R p).upper j)) →
    (∀ p ∈ I, (R p).lower target < finish ∧ start < (R p).upper target) →
    (∀ p ∈ I, (R p).lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (R p).lower target - start) →
    (∀ p ∈ I, finish ≤ (R p).upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - (R p).upper target) →
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((gap + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, (R p).SeparatedBy source ((targetGap + growth : ℕ) : ℤ) ∧
      (R p).SeparatedBy destination ((targetGap + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (native q) ((nativeGap + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        ((E p).lower target < start → (E p).lower target = (R p).lower target) ∧
        (finish < (E p).upper target → (E p).upper target = (R p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ)) ∧
      (∀ p ∈ I, (E p).SeparatedBy source (targetGap : ℤ) ∧ (E p).SeparatedBy destination (targetGap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (native q) (nativeGap : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by
  classical
  obtain ⟨C, hC, build⟩ := hP.exists_uniform_fixedMeshStationaryRod_four
  refine ⟨C, hC, ?_⟩
  intro M hM mesh hMesh hMP A source destination movie target gridPhase time height start finish phase bound gap targetGap nativeGap
    growth ι κ I R own helper J native hHeight hPeriod hStart hFinish hOrder hPhaseL hPhaseU hNest hWidth
    hOwn hShort hHelper hLateral hWall hMeet hLo hHi hApart hTargets hNative
  have each (p : ↥I) := build M hM mesh hMesh hMP A (R p) movie (own p) target (helper p) gridPhase time height start finish phase
    (hHelper p p.property).1 (hHelper p p.property).2.1 (hNest p p.property) (hWidth p p.property) (hOwn p p.property)
    hHeight hPeriod (hWall p p.property) (hHelper p p.property).2.2.1 (hHelper p p.property).2.2.2
    hStart hFinish hOrder hPhaseL hPhaseU (hMeet p p.property).1 (hMeet p p.property).2
    (hLo p p.property) (hHi p p.property)
  choose rounded hRounded using each
  let E (p : ι) := if hp : p ∈ I then rounded ⟨p, hp⟩ else R p
  have e (p : ι) (hp : p ∈ I) : E p = rounded ⟨p, hp⟩ := dif_pos hp
  have hAt (p : ι) (hp : p ∈ I) := hRounded ⟨p, hp⟩
  have hInner (p : ι) (hp : p ∈ I) : (R p).IsNestedIn (E p) := by
    rw [e p hp]
    exact (hAt p hp).1
  have hOuter (p : ι) (hp : p ∈ I) : (E p).IsNestedIn A := by
    rw [e p hp]
    exact (hAt p hp).2.1
  have hGrow (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ) := by
    rw [e p hp]
    obtain ⟨_, _, _, _, _, _, _, _, hG, _⟩ := hAt p hp
    exact hG j
  have hGrowLe (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (E p).lower j ≤ (growth : ℤ) ∧ (E p).upper j - (R p).upper j ≤ (growth : ℤ) :=
    ⟨(hGrow p hp j).1.le, (hGrow p hp j).2.le⟩
  have hGrid (p : ι) (hp : p ∈ I) := by
    obtain ⟨_, _, _, _, _, _, _, hG, _, _⟩ := hAt p hp
    exact hG
  have hNonspan (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ target) :
      A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j := by
    rw [e p hp]
    have hMeshZ := Int.natCast_pos.mpr hMesh
    rcases hLateral p hp j hj with hr | hr
    · have h := (hGrid p hp j hj).1
      rw [if_neg hr.ne'] at h
      exact Or.inl (by have hm := h.2.1; omega)
    · have h := (hGrid p hp j hj).2
      rw [if_neg hr.ne] at h
      exact Or.inr (by have hm := h.2.1; omega)
  have hPairs : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ) := by
    intro p hp q hq hne
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hGrowLe p hp) (hGrowLe q hq)
    simpa only [Nat.cast_add] using hApart hp hq hne
  have hProtect (p : ι) (hp : p ∈ I) (D : HalfOpenLatticeBox 3) (margin : ℕ)
      (hD : (R p).SeparatedBy D ((margin + growth : ℕ) : ℤ)) : (E p).SeparatedBy D (margin : ℤ) := by
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetC := 0) _ (hGrowLe p hp)
      (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    simpa only [Nat.cast_add, add_zero] using hD
  refine ⟨E, ?_, ?_, ?_, hGrow, ?_, hPairs, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [e p hp]
    obtain ⟨hN, hA, hl, hu, hCL, hCU, hPr, _, _, _⟩ := hAt p hp
    exact ⟨hN, hA, hl, hu, hCL, hCU, hPr⟩
  · intro p hp j hj
    obtain ⟨hl, hu⟩ := fixedMeshRod_grid_readback A (R p) (rounded ⟨p, hp⟩) target gridPhase mesh (hGrid p hp) j hj
    exact ⟨(e p hp).symm ▸ hl, (e p hp).symm ▸ hu, hNonspan p hp j hj⟩
  · intro p hp
    have axes : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by decide
    obtain ⟨j, k, hjk, hj, hk⟩ := axes target
    exact ⟨j, k, hjk, hNonspan p hp j hj, hNonspan p hp k hk⟩
  · intro p hp j hj
    have hg := hGrow p hp j
    have hw := hShort p hp j hj
    push_cast
    omega
  · exact fun p hp => ⟨hProtect p hp source targetGap (hTargets p hp).1,
      hProtect p hp destination targetGap (hTargets p hp).2⟩
  · exact fun p hp q hq => hProtect p hp (native q) nativeGap (hNative p hp q hq)
  · exact Finset.biUnion_mono (fun p hp => (hInner p hp).finsetCells_subset)
  · rw [extrudedRegion_sdiff_set, extrudedRegion_biUnion, extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion_relative I
    · intro p hp q hq hne
      exact extrudedRegion_disjoint movie time height ((hPairs hp hq hne).disjoint_finsetCells (Int.natCast_nonneg _))
    · intro p hp x hx
      rw [mem_extrudedRegion] at hx ⊢
      exact ⟨hx.1, hx.2.1, (hInner p hp).finsetCells_subset hx.2.2⟩
    · intro p hp
      rw [← extrudedRegion_sdiff_set, e p hp]
      obtain ⟨_, _, _, _, _, _, _, _, _, ht⟩ := hAt p hp
      exact ht



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryFamily_four_p2mProof_e567b18684b3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryFamily_four_p2mProof_e567b18684b3
