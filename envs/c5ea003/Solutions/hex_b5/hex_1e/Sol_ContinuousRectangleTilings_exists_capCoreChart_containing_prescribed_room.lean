-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_capCoreChart_containing_prescribed_room
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:49:20.642926+00:00
-- url     : https://prove2.me/submissions/a7326527-3b15-477b-9b9c-2ab43362b47f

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_52.hex_32.Thm_ContinuousRectangleTilings_exists_attachForeignAnnuli_preserving_cells
import Theorems.hex_6a.hex_7f.Thm_ContinuousRectangleTilings_exists_boundaryControlledRegularEnclosures
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving

/-! Actual coarse-grid neighbors at a free enclosure face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings







theorem ExteriorFatChart.enclosure_face_grid_neighbor {coarse : ℤ} {U : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hEndpoints : ∀ j, E.lower j ∈ levels j ∧ E.upper j ∈ levels j)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hSite : enclosureFaceNeighborSite E axis reflected ∈ U) :
    ∃ v, (if reflected then E.lower axis = (A.cell v).upper axis
      else E.upper axis = (A.cell v).lower axis) ∧
      ∀ j ≠ axis, coarse ≤ min (E.upper j) ((A.cell v).upper j) - max (E.lower j) ((A.cell v).lower j) := by
  classical
  rw [← A.cover] at hSite
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hSite
  have hu := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, ?_, ?_⟩
  · cases reflected
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at h
      change (A.cell v).lower axis ≤ E.upper axis ∧ E.upper axis < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).2
      simp only [Bool.false_eq_true, if_false]
      omega
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, if_true] at h
      change (A.cell v).lower axis ≤ E.lower axis - 1 ∧ E.lower axis - 1 < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).1
      simp only [if_true]
      omega
  · intro j hj
    have h := hu j
    simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at h
    have hlo := (hGrid v).level_outside (hEndpoints j).1
    have hhi := (hGrid v).level_outside (hEndpoints j).2
    have hlEq : (A.cell v).lower j = E.lower j := by omega
    have huLe : (A.cell v).upper j ≤ E.upper j := by have hp := hPos j; omega
    rw [min_eq_right huLe, hlEq, max_self]
    simpa only [hlEq] using A.width v j



end ContinuousRectangleTilings

end

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem controlled_enclosures_separated {d : ℕ} (R S E F : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hF : ∀ j, F.upper j - S.upper j ≤ 3 * C ∧ S.lower j - F.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy S (6 * C + gap)) : E.SeparatedBy F gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; have hf := hF j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; have hf := hF j; omega)⟩



end ContinuousRectangleTilings

end

/-! Boundary and nonspanning geometry retained by regular foreign enclosures. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxEnclosure_nested_of_ordered {d C : ℕ} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (lo hi : Fin d → ℕ)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C)
    (hOrder : ∀ j, (regularBoxEnclosure B C lo hi).lower j ≤ (regularBoxEnclosure B C lo hi).upper j) :
    (regularBoxEnclosure B C lo hi).IsNestedIn B := by
  intro j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) (hlo j) (Nat.zero_le (lo j))
  have hu := hm (hhi j) (le_refl (regularBoxWidth B j / C)) (hhi j)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hu
  exact ⟨hl, hOrder j, by change regularIntervalCut _ _ _ _ ≤ B.upper j; omega⟩

theorem controlled_enclosure_nonspanning_two (B R E : HalfOpenLatticeBox 3) (C : ℤ) (hC : 0 < C)
    (hBounds : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * C ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * C ≤ B.upper j - R.upper j)
    (hInnerLower : ∀ j, R.lower j = B.lower j ∨ C ≤ R.lower j - E.lower j)
    (hInnerUpper : ∀ j, R.upper j = B.upper j ∨ C ≤ E.upper j - R.upper j)
    (hNonspan : ProjectedRodExterior.NonspanningTwo B R) :
    ProjectedRodExterior.NonspanningTwo B E ∧ ProjectedRodExterior.NonspanningTwo E R := by
  have one (j : Fin 3) (h : B.lower j < R.lower j ∨ R.upper j < B.upper j) :
      (B.lower j < E.lower j ∨ E.upper j < B.upper j) ∧
      (E.lower j < R.lower j ∨ R.upper j < E.upper j) := by
    have hb := hBounds j
    rcases h with h | h
    · have hRaw : 4 * C ≤ R.lower j - B.lower j := (hLower j).resolve_left (by omega)
      have hLocal : C ≤ R.lower j - E.lower j := (hInnerLower j).resolve_left (by omega)
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · have hRaw : 4 * C ≤ B.upper j - R.upper j := (hUpper j).resolve_left (by omega)
      have hLocal : C ≤ E.upper j - R.upper j := (hInnerUpper j).resolve_left (by omega)
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨j, k, hjk, hj, hk⟩ := hNonspan
  exact ⟨⟨j, k, hjk, (one j hj).1, (one k hk).1⟩,
    ⟨j, k, hjk, (one j hj).2, (one k hk).2⟩⟩

theorem controlled_enclosure_free_face (B R E : HalfOpenLatticeBox 3) (C : ℤ) (hC : 0 < C)
    (hBounds : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * C ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * C ≤ B.upper j - R.upper j)
    (hInnerLower : ∀ j, R.lower j = B.lower j ∨ C ≤ R.lower j - E.lower j)
    (hInnerUpper : ∀ j, R.upper j = B.upper j ∨ C ≤ E.upper j - R.upper j)
    (hNonspan : ProjectedRodExterior.NonspanningTwo B R) :
    ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < E.lower axis ∧ E.lower axis < R.lower axis else
      R.upper axis < E.upper axis ∧ E.upper axis < B.upper axis := by
  obtain ⟨j, _, _, hj, _⟩ := hNonspan
  have hb := hBounds j
  rcases hj with h | h
  · have hr := (hLower j).resolve_left (by omega)
    have hl := (hInnerLower j).resolve_left (by omega)
    exact ⟨j, true, by constructor <;> omega⟩
  · have hr := (hUpper j).resolve_left (by omega)
    have hu := (hInnerUpper j).resolve_left (by omega)
    exact ⟨j, false, by constructor <;> omega⟩

end ContinuousRectangleTilings

end

/-! Sparse fat cuts from literal regular-grid enclosure endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_gap (start : ℤ) (width C k l : ℕ) (hC : 0 < C)
    (hk : k ≤ width / C) (hl : l ≤ width / C) (hkl : k < l) :
    (C : ℤ) ≤ regularIntervalCut start width C l - regularIntervalCut start width C k := by
  have hWidth := (regularIntervalCut_width start width C k hC (hkl.trans_le hl)).1
  have hMono := (regularIntervalCut_strictMonoOn start width C hC).monotoneOn
    (Nat.succ_le_of_lt (hkl.trans_le hl)) hl (Nat.succ_le_of_lt hkl)
  change regularIntervalCut start width C (k + 1) ≤ regularIntervalCut start width C l at hMono
  omega



theorem regularBoxEnclosure_hasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (lo hi : Fin d → ℕ) (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C) : HasRegularEndpoints B C (regularBoxEnclosure B C lo hi) :=
  fun j => ⟨lo j, hlo j, hi j, hhi j, rfl, rfl⟩



theorem sparseRegularEndpointLevels_card {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox d) (j : Fin d) :
    (sparseRegularEndpointLevels B I R j).card ≤ 2 * I.card + 2 := by
  classical
  have h0 := Finset.card_insert_le (B.lower j)
    (insert (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))
  have h1 := Finset.card_insert_le (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j))
  have h2 := Finset.card_union_le (I.image (fun r => (R r).lower j)) (I.image (fun r => (R r).upper j))
  have h3 : (I.image (fun r => (R r).lower j)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (fun r => (R r).upper j)).card ≤ I.card := Finset.card_image_le
  change (insert (B.lower j) (insert (B.upper j)
    (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))).card ≤ _
  omega

theorem sparseRegularEndpointLevels_are_cuts {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, HasRegularEndpoints B C (R r)) :
    ∀ j x, x ∈ sparseRegularEndpointLevels B I R j →
      ∃ k ≤ regularBoxWidth B j / C, x = regularIntervalCut (B.lower j) (regularBoxWidth B j) C k := by
  intro j x hx
  simp only [sparseRegularEndpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact ⟨0, Nat.zero_le _, (regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)).symm⟩
  · refine ⟨regularBoxWidth B j / C, le_rfl, ?_⟩
    rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j]
    omega
  · obtain ⟨lo, hlo, hi, hhi, hl, hh⟩ := hR r hr j
    exact ⟨lo, hlo, hl⟩
  · obtain ⟨lo, hlo, hi, hhi, hl, hh⟩ := hR r hr j
    exact ⟨hi, hhi, hh⟩

/-- Only actual enclosure endpoints are retained. Thus the number of
cuts is independent of all rod lengths and ambient side lengths, while
their fat spacing is proved from the regular-grid construction. -/
theorem exists_sparseRegularEndpointCuts {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (N : ℕ) (hN : I.card ≤ N)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, HasRegularEndpoints B C (R r)) :
    ∃ levels : Fin d → Finset ℤ,
      (∀ j, (levels j).card ≤ 2 * N + 2) ∧
      (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
      (∀ r ∈ I, ∀ j, (R r).lower j ∈ levels j ∧ (R r).upper j ∈ levels j) ∧
      ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (C : ℤ) ≤ y - x := by
  classical
  refine ⟨sparseRegularEndpointLevels B I R, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (sparseRegularEndpointLevels_card B I R j).trans (by omega)
  · intro j
    simp [sparseRegularEndpointLevels]
  · intro r hr j
    simp only [sparseRegularEndpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))⟩
  · intro j x y hx hy hxy
    obtain ⟨k, hk, rfl⟩ := sparseRegularEndpointLevels_are_cuts hC B I R hB hR j x hx
    obtain ⟨l, hl, rfl⟩ := sparseRegularEndpointLevels_are_cuts hC B I R hB hR j y hy
    have hkl : k < l := by
      by_contra! h
      have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn hl hk h
      omega
    exact regularIntervalCut_gap _ _ _ _ _ hC hk hl hkl

end ContinuousRectangleTilings

end

/-! Retain an actual preselected endpoint room in the cap core chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

/-- The room is kept whole even if an unrelated collar projects a cut
across it. Foreign collar annuli are attached before the rounded room
is restored as one chart cell. -/
theorem exists_capCoreChart_containing_prescribed_room_p2mProof_3bddea17602b
    {ι : Type} (I : Finset ι) (B room : HalfOpenLatticeBox 3) (raw : ι → HalfOpenLatticeBox 3)
    (fat C : ℕ) (hFat : 0 < fat) (hBig : 27 * fat < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hRoom : room.IsNestedIn B) (hRoomPos : ∀ j, room.lower j < room.upper j)
    (hRoomLower : ∀ j, 4 * (C : ℤ) ≤ room.lower j - B.lower j)
    (hRoomUpper : ∀ j, 4 * (C : ℤ) ≤ B.upper j - room.upper j)
    (hNest : ∀ p ∈ I, (raw p).IsNestedIn B)
    (hSize : ∀ p ∈ I, ∀ j, (C : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (hSpan : ∀ p ∈ I, NonspanningTwo B (raw p))
    (hLo : ∀ p ∈ I, ∀ j, (raw p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (raw p).lower j - B.lower j)
    (hHi : ∀ p ∈ I, ∀ j, (raw p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (raw p).upper j)
    (hPair : (I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) (6 * (C : ℤ) + 1))
    (hClear : ∀ p ∈ I, room.SeparatedBy (raw p) (6 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells)),
      A.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card + 1 ∧
      ∃ mark, room.IsNestedIn (A.cell mark) := by
  let J := (Finset.univ : Finset Unit).disjSum I
  let original : Unit ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim (fun _ => room) raw
  have hC : 0 < C := by omega
  have hCZ := Int.natCast_pos.mpr hC
  have hFine : fat ≤ C := by omega
  have hjNest (p : Unit ⊕ ι) (hp : p ∈ J) : (original p).IsNestedIn B := by
    cases p with
    | inl p => exact hRoom
    | inr p => exact hNest p (Finset.inr_mem_disjSum.mp hp)
  have hjPos (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) : (original p).lower j < (original p).upper j := by
    cases p with
    | inl p => exact hRoomPos j
    | inr p => exact lt_of_sub_pos (hCZ.trans_le (hSize p (Finset.inr_mem_disjSum.mp hp) j))
  have hjLo (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (original p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (original p).lower j - B.lower j := by
    cases p with
    | inl p => exact Or.inr (hRoomLower j)
    | inr p => exact hLo p (Finset.inr_mem_disjSum.mp hp) j
  have hjHi (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (original p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (original p).upper j := by
    cases p with
    | inl p => exact Or.inr (hRoomUpper j)
    | inr p => exact hHi p (Finset.inr_mem_disjSum.mp hp) j
  have hjSpan (p : Unit ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (original p) := by
    cases p with
    | inl p =>
      have h (j : Fin 3) : B.lower j < room.lower j := by have hh := hRoomLower j; omega
      exact ⟨0, 1, by decide, Or.inl (h 0), Or.inl (h 1)⟩
    | inr p => exact hSpan p (Finset.inr_mem_disjSum.mp hp)
  obtain ⟨lower, upper, hlo, hhi, hRin, hPadLo, hPadHi, hContLo, hContHi⟩ :=
    exists_boundaryControlledRegularEnclosures hC B J original hB hjNest
      (fun p hp j => (hjLo p hp j).imp_right (fun h => by omega))
      (fun p hp j => (hjHi p hp j).imp_right (fun h => by omega))
  let near (p : Unit ⊕ ι) := regularBoxEnclosure B C (lower p) (upper p)
  let host := near (.inl ())
  let E (p : ι) := near (.inr p)
  have hNear (p : Unit ⊕ ι) (hp : p ∈ J) : (near p).IsNestedIn B :=
    regularBoxEnclosure_nested_of_ordered hC B (lower p) (upper p) hB (hlo p) (hhi p)
      (fun j => ((hRin p hp j).1.trans (hRin p hp j).2.1).trans (hRin p hp j).2.2)
  have hPos (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (near p).lower j < (near p).upper j :=
    (hRin p hp j).1.trans_lt ((hjPos p hp j).trans_le (hRin p hp j).2.2)
  have hStep (p : Unit ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      (near p).upper j - (original p).upper j ≤ 3 * (C : ℤ) ∧
      (original p).lower j - (near p).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadHi p hp j).2, (hPadLo p hp j).2⟩
  have hSpans (p : Unit ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (near p) ∧ NonspanningTwo (near p) (original p) :=
    controlled_enclosure_nonspanning_two B (original p) (near p) C hCZ (hStep p hp)
      (hjLo p hp) (hjHi p hp) (hContLo p hp) (hContHi p hp) (hjSpan p hp)
  have hReg (p : Unit ⊕ ι) (_hp : p ∈ J) : HasRegularEndpoints B C (near p) :=
    regularBoxEnclosure_hasRegularEndpoints B C (lower p) (upper p) (hlo p) (hhi p)
  have hRoomJ : (Sum.inl () : Unit ⊕ ι) ∈ J := Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
  have hInJ (p : ι) (hp : p ∈ I) : (Sum.inr p : Unit ⊕ ι) ∈ J := Finset.inr_mem_disjSum.mpr hp
  have hSeparated : (J : Set (Unit ⊕ ι)).Pairwise fun p q => (near p).SeparatedBy (near q) 1 := by
    intro p hp q hq hn
    apply controlled_enclosures_separated (original p) (original q) (near p) (near q) C 1
      (hStep p hp) (hStep q hq)
    rcases p with p | p <;> rcases q with q | q
    · exact (hn (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · exact hClear q (Finset.inr_mem_disjSum.mp hq)
    · obtain ⟨j, hj⟩ := hClear p (Finset.inr_mem_disjSum.mp hp)
      exact ⟨j, hj.symm⟩
    · exact hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inr h))
  let fixed (_ : Unit) := host
  let coarse := B.finsetCells \ (host.finsetCells ∪ I.biUnion fun p => (E p).finsetCells)
  have hRegion : cohortCommonExterior B J near = coarse := by
    unfold cohortCommonExterior
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p | p, hp, hx⟩
      · cases p
        exact Or.inl hx
      · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hx⟩
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact ⟨.inl (), hRoomJ, hx⟩
      · exact ⟨.inr p, hInJ p hp, hx⟩
  have hHostFace : B.lower 0 < host.lower 0 := by
    have h := hRoomLower 0
    have hs := (hStep (.inl ()) hRoomJ 0).2
    change room.lower 0 - host.lower 0 ≤ _ at hs
    omega
  have hSite := enclosureFaceNeighborSite_mem_exterior B J near (.inl ()) hRoomJ host rfl 0 true
    (hNear (.inl ()) hRoomJ) (hPos (.inl ()) hRoomJ) hHostFace
    (fun q hq hn => hSeparated hRoomJ hq hn.symm)
  obtain ⟨levels, hLevelCount, hWall, hCut, hGaps⟩ :=
    exists_sparseRegularEndpointCuts hC B J near (I.card + 1) (by simp [J, Nat.add_comm]) hB hReg
  obtain ⟨n, boxes, root, hCount, hCover, hBoxes, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B J near (2 * (I.card + 1) + 2) C
      hLevelCount hWall hCut hGaps (connected_exterior J B near hNear hPos (fun p hp => (hSpans p hp).1) hSeparated)
      ⟨_, hSite⟩
  let chart : ExteriorFatChart C (B.finsetCells \
      ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (E p).finsetCells)) :=
    ⟨n, boxes, root, by simpa [fixed, coarse] using hCover.trans hRegion, hBoxes, hWidth, hPath⟩
  have hFree (p : ι) (hp : p ∈ I) := controlled_enclosure_free_face B (raw p) (E p) C hCZ
    (hStep (.inr p) (hInJ p hp)) (hLo p hp) (hHi p hp)
    (hContLo (.inr p) (hInJ p hp)) (hContHi (.inr p) (hInJ p hp)) (hSpan p hp)
  obtain ⟨A, hA, hKeep, _⟩ := exists_attachForeignAnnuli_preserving_cells fat hFat C (Int.ofNat_lt.mpr hBig)
    B fixed I E raw levels chart hGrid (fun p hp => hCut (.inr p) (hInJ p hp))
    (fun p hp => hNear (.inr p) (hInJ p hp)) (fun p hp => hRin (.inr p) (hInJ p hp))
    (fun p hp j => (Int.ofNat_le.mpr hFine).trans (hSize p hp j))
    (fun p hp j => (hPadLo (.inr p) (hInJ p hp) j).1.imp_right ((Int.ofNat_le.mpr hFine).trans ·))
    (fun p hp j => (hPadHi (.inr p) (hInJ p hp) j).1.imp_right ((Int.ofNat_le.mpr hFine).trans ·))
    (fun p hp => (hSpans (.inr p) (hInJ p hp)).2)
    (fun p hp q hq hn => hSeparated (hInJ p hp) (hInJ q hq) (fun he => hn (Sum.inr.inj he)))
    (fun p hp v => by cases v; exact hSeparated (hInJ p hp) hRoomJ (by simp))
    hFree
  have hSite' : enclosureFaceNeighborSite host 0 true ∈
      B.finsetCells \ ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (E p).finsetCells) := by
    simpa [fixed, coarse, ← hRegion] using hSite
  obtain ⟨v, hContact, hTangent⟩ := chart.enclosure_face_grid_neighbor levels hGrid host 0 true
    (hCut (.inl ()) hRoomJ) (hPos (.inl ()) hRoomJ) hSite'
  obtain ⟨owner, hOwner⟩ := hKeep v
  have hHW (j : Fin 3) : (fat : ℤ) ≤ host.upper j - host.lower j := by
    have p := hPadLo (.inl ()) hRoomJ j
    have hne : room.lower j ≠ B.lower j := by have h := hRoomLower j; omega
    have hMargin := (hContLo (.inl ()) hRoomJ j).resolve_left hne
    have h := hRin (.inl ()) hRoomJ j
    have hf := Int.ofNat_le.mpr hFine
    change room.lower j - host.lower j ≥ _ at hMargin
    change host.lower j ≤ room.lower j ∧ room.lower j ≤ room.upper j ∧ room.upper j ≤ host.upper j at h
    omega
  let patch (_ : Unit) := ExteriorFatChart.of_box host fat hHW
  have hAttach (_ : Unit) : ∃ u w, FatRectangularFaceAdjacent fat (A.cell u) ((patch ()).cell w) := by
    refine ⟨owner, (patch ()).root, 0, ?_, ?_⟩
    · change (A.cell owner).upper 0 = host.lower 0 ∨ host.upper 0 = (A.cell owner).lower 0
      rw [hOwner]
      exact Or.inl hContact.symm
    · intro j hj
      change (fat : ℤ) ≤ min ((A.cell owner).upper j) (host.upper j) -
        max ((A.cell owner).lower j) (host.lower j)
      rw [hOwner, min_comm, max_comm]
      exact (Int.ofNat_le.mpr hFine).trans (hTangent j hj)
  have hAway (_ : Unit) : Disjoint (B.finsetCells \
      ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪ I.biUnion fun p => (raw p).finsetCells))
      host.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(), Finset.mem_univ _, h⟩))
  obtain ⟨F, hF, _, hMark⟩ := A.attach_preserving (fun _ : Unit => host.finsetCells) patch hAway
    (fun _ _ hn => (hn (Subsingleton.elim _ _)).elim) hAttach
  have hHostOutside : host.finsetCells ⊆ B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hNear (.inl ()) hRoomJ).finsetCells_subset hx, ?_⟩
    intro hu
    obtain ⟨p, hp, hpX⟩ := Finset.mem_biUnion.mp hu
    have h := hSeparated hRoomJ (hInJ p hp) (by simp)
    exact Finset.disjoint_left.mp (h.disjoint_finsetCells (by norm_num)) hx
      ((hRin (.inr p) (hInJ p hp)).finsetCells_subset hpX)
  have hFinal : (B.finsetCells \ ((Finset.univ.biUnion fun v => (fixed v).finsetCells) ∪
      I.biUnion (fun p => (raw p).finsetCells))) ∪ (Finset.univ.biUnion fun _ : Unit => host.finsetCells) =
      B.finsetCells \ I.biUnion (fun p => (raw p).finsetCells) := by
    ext x
    have hs : x ∈ host.finsetCells → x ∈ B.finsetCells ∧ x ∉ I.biUnion (fun p => (raw p).finsetCells) :=
      fun h => Finset.mem_sdiff.mp (hHostOutside h)
    simp only [fixed, Finset.mem_union, Finset.mem_sdiff]
    have hc : (Finset.univ.biUnion fun _ : Unit => host.finsetCells) = host.finsetCells := by simp
    simp only [hc]
    tauto
  have hFData : F.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card + 1 ∧
      ∃ mark, room.IsNestedIn (F.cell mark) := by
    refine ⟨?_, ?_⟩
    · rw [hF]
      have hb : A.count ≤ ((2 * (I.card + 1) + 2) * (2 * (I.card + 1) + 2)) ^ 3 + 27 * I.card :=
        hA.trans (Nat.add_le_add_right hCount _)
      simpa [patch, ExteriorFatChart.of_box] using Nat.add_le_add_right hb 1
    · obtain ⟨v, hv⟩ := hMark () (patch ()).root
      change F.cell v = host at hv
      exact ⟨v, hv.symm ▸ hRin (.inl ()) hRoomJ⟩
  exact hFinal ▸ ⟨F, hFData⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_capCoreChart_containing_prescribed_room_p2mProof_3bddea17602b := @ContinuousRectangleTilings.exists_capCoreChart_containing_prescribed_room_p2mProof_3bddea17602b
