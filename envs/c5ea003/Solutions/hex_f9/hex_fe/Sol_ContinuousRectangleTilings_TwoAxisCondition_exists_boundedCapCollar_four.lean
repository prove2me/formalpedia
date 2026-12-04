-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_boundedCapCollar_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:06:30.288881+00:00
-- url     : https://prove2.me/submissions/a2c40516-c0dd-416f-a247-598aee6a3739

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
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_5a.hex_92.Thm_ContinuousRectangleTilings_StationaryColumnCollar_ambientColumnCollar_spec
import Theorems.hex_17.hex_89.Thm_ContinuousRectangleTilings_StationaryColumnCollar_exists_rawStationaryCapCollar_four

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox



end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar







/-- A literal box contained in the ambient complement of a collar is
separated from the physical footprint by the full collar width. -/
theorem outsideColumnCollar_box_separated {ambient physical candidate : HalfOpenLatticeBox 3} {W : ℕ}
    (hCandidate : candidate.IsNestedIn ambient)
    (hC : ∀ j, candidate.lower j < candidate.upper j) (hP : ∀ j, physical.lower j < physical.upper j)
    (hSep : Disjoint candidate.cells (ambientColumnCollar ambient physical W).cells) :
    candidate.SeparatedBy physical (W : ℤ) := by
  let E := ambientColumnCollar ambient physical W
  have hE (j : Fin 3) : E.lower j < E.upper j := by
    have hp := hP j
    by_cases hlo : physical.lower j = ambient.lower j <;> by_cases hup : physical.upper j = ambient.upper j
    all_goals simp only [E, ambientColumnCollar, hlo, hup, if_true, if_false]
    all_goals omega
  obtain ⟨j, hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hC hE hSep
  refine ⟨j, ?_⟩
  have hp := hCandidate j
  have hc := hC j
  rcases hj with hj | hj
  · left
    by_cases he : physical.lower j = ambient.lower j
    · have h := show E.lower j = ambient.lower j by simp [E, ambientColumnCollar, he]
      omega
    · have h := show E.lower j = physical.lower j - (W : ℤ) by simp [E, ambientColumnCollar, he]
      omega
  · right
    by_cases he : physical.upper j = ambient.upper j
    · have h := show E.upper j = ambient.upper j by simp [E, ambientColumnCollar, he]
      omega
    · have h := show E.upper j = physical.upper j + (W : ℤ) by simp [E, ambientColumnCollar, he]
      omega

end ContinuousRectangleTilings.StationaryColumnCollar

end

/-! Indexed cap collar primitives and their exact stationary remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_capCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ a.2 - a.1 = W) →
      (∀ j, ∃ b : Bool, (j, b) ∈ StationaryColumnCollar.availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      (M : ℤ) ∣ W → cutoff ≤ height →
      Nonempty (CapCollarPrimitives P M movie start height radius space outer inner) := by
  classical
  obtain ⟨cutoff, build⟩ := StationaryColumnCollar.exists_rawStationaryCapCollar_four hP M hM radius hR
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  obtain ⟨selected, labels, direct, hCount, hRaw, hDis, hDirectDis, hCover, hTile, hZero⟩ :=
    build outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  let faces := StationaryColumnCollar.availableFaces outer inner
  let index : Fin faces.card ≃ ↥faces := faces.equivFin.symm
  let patch (p : Fin faces.card) := StationaryColumnCollar.facePatch outer inner selected (index p).val
  let portBase := fun p => labels (index p)
  have hEq : (Finset.univ : Finset (Fin faces.card)).biUnion (fun p => (patch p).finsetCells) =
      (Finset.univ : Finset ↥faces).biUnion
        (fun f => (StationaryColumnCollar.facePatch outer inner selected f.val).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨index p, hp⟩, fun ⟨f, hf⟩ => ⟨index.symm f, by simpa [patch] using hf⟩⟩
  exact ⟨{
    count := faces.card
    count_le := hCount
    box := patch
    normal := fun p => (index p).val.1
    side := fun p => (index p).val.2
    side_available := fun p => (index p).property
    normal_bounds := fun p => StationaryColumnCollar.facePatch_support outer inner selected (index p).val
    baseline := portBase
    normal_pos := fun p => (hRaw (index p)).1
    periodic := fun p => (hRaw (index p)).2.1
    baselines := fun p => (hRaw (index p)).2.2.1
    clear := fun p => (hRaw (index p)).2.2.2
    disjoint := fun _ _ h => hDis (fun he => h (index.injective he))
    direct := direct
    directDisjoint := hEq.symm ▸ hDirectDis
    cover := hEq.symm ▸ hCover
    positive := hTile
    charge := hZero }⟩

end ContinuousRectangleTilings

end

/-! Preserve the fixed normal padding at every stationary collar outlet. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

theorem facePatch_normal_margin {B F : HalfOpenLatticeBox 3} (W : ℕ)
    (selected : Fin 3 → Bool) (side : Fin 3 × Bool) (pad : ℤ)
    (hF : F.IsNestedIn B) (hFat : ∀ j, pad ≤ F.upper j - F.lower j)
    (hBoundary : ∀ j,
      (F.lower j = B.lower j ∨ (W : ℤ) + pad ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ (W : ℤ) + pad ≤ B.upper j - F.upper j))
    (hSide : side ∈ availableFaces (ambientColumnCollar B F W) F) :
    let p := facePatch (ambientColumnCollar B F W) F selected side
    B.lower side.1 + pad ≤ p.lower side.1 ∧ p.upper side.1 + pad ≤ B.upper side.1 := by
  intro p
  obtain ⟨axis, sign⟩ := side
  change B.lower axis + pad ≤ p.lower axis ∧ p.upper axis + pad ≤ B.upper axis
  have hOpen := (Finset.mem_filter.mp hSide).2
  have hCut := facePatch_support (ambientColumnCollar B F W) F selected (axis, sign)
  change p.lower axis = (annularGridInterval (ambientColumnCollar B F W) F axis (some sign)).1 ∧
    p.upper axis = (annularGridInterval (ambientColumnCollar B F W) F axis (some sign)).2 at hCut
  have hFit := hF axis
  have hWide := hFat axis
  cases sign
  · change (ambientColumnCollar B F W).lower axis < F.lower axis at hOpen
    change p.lower axis = (ambientColumnCollar B F W).lower axis ∧ p.upper axis = F.lower axis at hCut
    have hContact : F.lower axis ≠ B.lower axis := by
      intro he
      simp only [ambientColumnCollar, he, if_true, lt_self_iff_false] at hOpen
    have hGap := (hBoundary axis).1.resolve_left hContact
    have hlo : (ambientColumnCollar B F W).lower axis = F.lower axis - (W : ℤ) := by
      simp [ambientColumnCollar, hContact]
    rw [hlo] at hCut
    exact ⟨by omega, by omega⟩
  · change F.upper axis < (ambientColumnCollar B F W).upper axis at hOpen
    change p.lower axis = F.upper axis ∧ p.upper axis = (ambientColumnCollar B F W).upper axis at hCut
    have hContact : F.upper axis ≠ B.upper axis := by
      intro he
      simp only [ambientColumnCollar, he, if_true, lt_self_iff_false] at hOpen
    have hGap := (hBoundary axis).2.resolve_left hContact
    have hhi : (ambientColumnCollar B F W).upper axis = F.upper axis + (W : ℤ) := by
      simp [ambientColumnCollar, hContact]
    rw [hhi] at hCut
    exact ⟨by omega, by omega⟩


/-- A nonempty available collar wing never moves a source endpoint
into the protected interval next to an ambient normal face. -/
theorem annularGridInterval_normal_margin {B F : HalfOpenLatticeBox 3} (W : ℕ)
    (axis : Fin 3) (side : Bool) (pad : ℤ)
    (hF : F.IsNestedIn B) (hFat : ∀ j, pad ≤ F.upper j - F.lower j)
    (hBoundary : ∀ j,
      (F.lower j = B.lower j ∨ (W : ℤ) + pad ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ (W : ℤ) + pad ≤ B.upper j - F.upper j))
    (hSide : (axis, side) ∈ availableFaces (ambientColumnCollar B F W) F) :
    let interval := annularGridInterval (ambientColumnCollar B F W) F axis (some side)
    B.lower axis + pad ≤ interval.1 ∧ interval.2 + pad ≤ B.upper axis := by
  let selection : Fin 3 → Bool := fun _ => false
  let patch := facePatch (ambientColumnCollar B F W) F selection (axis, side)
  have h := facePatch_normal_margin W selection (axis, side) pad hF hFat hBoundary hSide
  change B.lower axis + pad ≤ patch.lower axis ∧ patch.upper axis + pad ≤ B.upper axis at h
  have hp := facePatch_support (ambientColumnCollar B F W) F selection (axis, side)
  change patch.lower axis = _ ∧ patch.upper axis = _ at hp
  rw [hp.1, hp.2] at h
  exact h

end ContinuousRectangleTilings.StationaryColumnCollar

end

/-! Actual bounded-column collars with late workspace and fixed
original physical thickness. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem TwoAxisCondition.exists_boundedCapCollar_four_p2mProof_edb28351dd84 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 ≤ radius)
    (pad : ℕ) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (A F : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height W margin : ℕ) (space : ℤ),
      F.IsNestedIn A → (∀ j, (threshold : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, F.upper j - F.lower j < A.upper j - A.lower j) →
      (∀ j, (F.lower j = A.lower j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
        (F.upper j = A.upper j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ A.upper j - F.upper j)) →
      (M : ℕ) ∣ W → threshold ≤ W → threshold ≤ height →
      0 ≤ space → space + 2 * radius + (M : ℤ) < (W : ℤ) →
      let E := ambientColumnCollar A F W
      F.IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (W : ℤ) ≤ E.upper j - E.lower j) ∧
      (∀ j, F.lower j - E.lower j ≤ (W : ℤ) ∧ E.upper j - F.upper j ≤ (W : ℤ)) ∧
      (∀ j,
        (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)) ∧
      (∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy E 0 → Q.SeparatedBy F space) ∧
      ∃ S : CapCollarPrimitives P M movie start height radius space E F,
        ∀ p, let j := S.normal p
          (S.box p).lower j ≥ A.lower j + (pad : ℤ) ∧ (S.box p).upper j + (pad : ℤ) ≤ A.upper j := by
  obtain ⟨cutoff, collars⟩ := hP.exists_capCollarPrimitives_four M hM radius hRadius
  let need := (2 * radius + (M : ℤ)).toNat + 1
  let threshold := max cutoff (max need (max 1 pad))
  have hOne : 1 ≤ threshold := (le_max_left 1 pad).trans ((le_max_right need _).trans (le_max_right _ _))
  have hNeed : need ≤ threshold := (le_max_left need _).trans (le_max_right _ _)
  have hPad : pad ≤ threshold := (le_max_right 1 pad).trans ((le_max_right need _).trans (le_max_right _ _))
  have hCut : cutoff ≤ threshold := le_max_left _ _
  refine ⟨threshold, lt_of_lt_of_le Nat.zero_lt_one hOne, ?_⟩
  intro A F movie start height W margin space hNest hInner hShort hFar hPer hW hHeight hSpace hWide E
  have hWpos : 0 < W := (lt_of_lt_of_le Nat.zero_lt_one hOne).trans_le hW
  have hFPos (j : Fin 3) : F.lower j < F.upper j := by
    have h := hInner j
    have h₁ : (1 : ℤ) ≤ threshold := Int.ofNat_le.mpr hOne
    omega
  have hNear (j : Fin 3) :
      (F.lower j = A.lower j ∨ (W : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ (W : ℤ) ≤ A.upper j - F.upper j) := by
    have h := hFar j
    push_cast at h
    have hNN := Int.natCast_nonneg (max margin pad)
    exact ⟨h.1.imp_right (fun h => by omega), h.2.imp_right (fun h => by omega)⟩
  obtain ⟨hInnerE, hEA, hGrow, hWidths, hFaces⟩ := ambientColumnCollar_spec A F W hWpos hNest hShort hNear
  have hWall (j : Fin 3) :
      (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j) := by
    have h := hFar j
    have hh : (margin : ℤ) ≤ max margin pad := Int.ofNat_le.mpr (le_max_left _ _)
    have hr := hGrow j
    push_cast at h
    constructor
    · rcases h.1 with he | hb
      · exact Or.inl (by simp [E, ambientColumnCollar, he])
      · right
        change (margin : ℤ) ≤ (ambientColumnCollar A F W).lower j - A.lower j
        omega
    · rcases h.2 with he | hb
      · exact Or.inl (by simp [E, ambientColumnCollar, he])
      · right
        change (margin : ℤ) ≤ A.upper j - (ambientColumnCollar A F W).upper j
        omega
  have hSpaceGuard (Q : HalfOpenLatticeBox 3) (hQ : Q.IsNestedIn A)
      (hQP : ∀ j, Q.lower j < Q.upper j) (hD : Q.SeparatedBy E 0) : Q.SeparatedBy F space := by
    have h := outsideColumnCollar_box_separated (W := W) hQ hQP hFPos (by
      have hDis := hD.disjoint_finsetCells le_rfl
      apply Set.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp hDis ((Q.mem_finsetCells_iff u).mpr hu) ((E.mem_finsetCells_iff u).mpr hv))
    apply h.lower_gap
    have hMp : (0 : ℤ) ≤ (M : ℤ) := by positivity
    omega
  have hEW (j : Fin 3) : (W : ℤ) ≤ E.upper j - E.lower j := by
    have hSize := hShort j
    have hNested := hNest j
    by_cases hl : F.lower j = A.lower j <;> by_cases hu : F.upper j = A.upper j
    all_goals simp only [E, ambientColumnCollar, hl, hu, if_true, if_false] <;> omega
  have hNeed' : 2 * radius + (M : ℤ) < (threshold : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * radius + (M : ℤ) := by positivity
    have h : (need : ℤ) ≤ threshold := Int.ofNat_le.mpr hNeed
    dsimp only [need] at h
    rw [Nat.cast_add, Int.toNat_of_nonneg h0] at h
    omega
  obtain ⟨S⟩ := collars E F W space movie start height hInnerE
    (fun j => (Int.ofNat_le.mpr hCut).trans (hInner j))
    (fun j => hNeed'.trans_le (hInner j)) hWidths hFaces hSpace hWide
    (Int.ofNat_le.mpr (hCut.trans hW)) (by exact_mod_cast hPer) (hCut.trans hHeight)
  refine ⟨hInnerE, hEA, hEW, (fun j => ⟨(hGrow j).2.1, (hGrow j).2.2.2⟩),
    hWall, hSpaceGuard, S, ?_⟩
  intro p j
  have hPadInner (k : Fin 3) : (pad : ℤ) ≤ F.upper k - F.lower k :=
    (Int.ofNat_le.mpr hPad).trans (hInner k)
  have hFarPad (k : Fin 3) :
      (F.lower k = A.lower k ∨ (W : ℤ) + (pad : ℤ) ≤ F.lower k - A.lower k) ∧
      (F.upper k = A.upper k ∨ (W : ℤ) + (pad : ℤ) ≤ A.upper k - F.upper k) := by
    have h := hFar k
    have hh : (pad : ℤ) ≤ max margin pad := Int.ofNat_le.mpr (le_max_right _ _)
    push_cast at h
    exact ⟨h.1.imp_right (fun h => by omega), h.2.imp_right (fun h => by omega)⟩
  have h := annularGridInterval_normal_margin W j (S.side p) (pad : ℤ)
    hNest hPadInner hFarPad (S.side_available p)
  let w := annularGridInterval E F j (some (S.side p))
  change A.lower j + (pad : ℤ) ≤ w.1 ∧ w.2 + (pad : ℤ) ≤ A.upper j at h
  have hS := S.normal_bounds p
  change (S.box p).lower j = w.1 ∧ (S.box p).upper j = w.2 at hS
  rwa [hS.1, hS.2]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_boundedCapCollar_four_p2mProof_edb28351dd84 := @ContinuousRectangleTilings.TwoAxisCondition.exists_boundedCapCollar_four_p2mProof_edb28351dd84
