-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_centralForeignChart_with_collars
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:44:39.336167+00:00
-- url     : https://prove2.me/submissions/67c9b122-c992-4965-8379-dd1530f6c8ba

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_6a.hex_7f.Thm_ContinuousRectangleTilings_exists_boundaryControlledRegularEnclosures
import Theorems.hex_70.hex_fd.Thm_ContinuousRectangleTilings_exists_attachForeignAnnuli_with_cells

/-! Actual coarse-grid neighbors at a free enclosure face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings



theorem enclosureFaceNeighborSite_avoids (E R : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hPos : ∀ j, E.lower j < E.upper j)
    (hSep : E.SeparatedBy R 1) : enclosureFaceNeighborSite E axis reflected ∉ R.finsetCells := by
  intro hu
  obtain ⟨j, hs | hs⟩ := hSep
  all_goals
    have hr := ((R.mem_finsetCells_iff _).mp hu) j
    have hp := hPos j
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [enclosureFaceNeighborSite, Function.update_self,
        Bool.false_eq_true, if_false, if_true] at hr <;> omega
    · simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at hr
      omega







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

theorem controlled_enclosure_avoids {d : ℕ} (R E W : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy W (3 * C + gap)) : E.SeparatedBy W gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; omega)⟩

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

/-!
# A central physical chart with arbitrarily long foreign rods

Only regular enclosure endpoints enter the coarse grid. Each raw foreign
face is retained in an independent annular chart. Actual clipped collars
prove the coarse exterior connected, and actual free enclosure faces
attach every local chart. No raw global endpoint-spacing hypothesis is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

private theorem removed_region_foreign_connected {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (E : ι → HalfOpenLatticeBox 3)
    (hW : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B) (hPos : ∀ r ∈ I, ∀ j, (E r).lower j < (E r).upper j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (E r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) ∪
        {u | ∃ r ∈ I, u ∈ (E r).cells})) := by
  classical
  let U := B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))
  let collar (r : ι) := (collarOuter B (E r)).cells \ (E r).cells
  have hPath (r : ι) (hr : r ∈ I) : RegionPathConnected LatticeUnitAdjacent (collar r) := by
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (collar_connected B (E r) (hNest r hr) (hPos r hr) (hNonspan r hr) hu hv)
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  have hSafe (r : ι) (hr : r ∈ I) : collar r ⊆ U \ {u | ∃ t ∈ I, u ∈ (E t).cells} := by
    intro u hu
    have hAmbient := (nested_collar B (E r) (hNest r hr)).2
    refine ⟨⟨fun j => ⟨(hAmbient j).1.trans (hu.1 j).1,
      (hu.1 j).2.trans_le (hAmbient j).2.2⟩, ?_⟩, ?_⟩
    · intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      exact Set.disjoint_left.mp (clipped_collar_avoids_box B (E r) (W v) (hClear r hr v)) hu.1
        (((W v).mem_finsetCells_iff _).mp hv)
    · rintro ⟨t, ht, hut⟩
      by_cases he : r = t
      · subst t
        exact hu.2 hut
      · exact Set.disjoint_left.mp (clipped_collar_avoids_box B (E r) (E t) (hPair hr ht he)) hu.1 hut
  have hFront (r : ι) (_ : r ∈ I) {u v : Site 3}
      (hu : u ∈ U \ (E r).cells) (_ : v ∈ U) (hv : v ∈ (E r).cells)
      (hUV : LatticeUnitAdjacent u v) : u ∈ collar r := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have hj := hv j
    have hStep : (E r).lower j - 1 ≤ u j ∧ u j < (E r).upper j + 1 := by
      by_cases h : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j h]
        omega
    exact ⟨max_le (hu.1.1 j).1 hStep.1, lt_min (hu.1.1 j).2 hStep.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun r => (E r).cells) collar hW hPath
    (fun r hr => collar_nonempty B (E r) (hNest r hr) (hPos r hr) (hNonspan r hr)) hSafe hFront
  have hEq : U \ {u | ∃ r ∈ I, u ∈ (E r).cells} =
      B.cells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) ∪
        {u | ∃ r ∈ I, u ∈ (E r).cells}) := by ext u; simp only [U, Set.mem_diff, Set.mem_union]; tauto
  rwa [hEq] at hp

private theorem protected_face_neighbor_mem {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (E : ι → HalfOpenLatticeBox 3) (r : ι) (hr : r ∈ I) (axis : Fin 3) (reflected : Bool)
    (hNest : (E r).IsNestedIn B) (hPos : ∀ j, (E r).lower j < (E r).upper j)
    (hFace : if reflected then B.lower axis < (E r).lower axis else (E r).upper axis < B.upper axis)
    (hPair : ∀ t ∈ I, t ≠ r → (E r).SeparatedBy (E t) 1)
    (hClear : ∀ v, (E r).SeparatedBy (W v) 1) :
    enclosureFaceNeighborSite (E r) axis reflected ∈ B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells) := by
  classical
  have hs := enclosureFaceNeighborSite_mem_exterior B I E r hr (E r) rfl axis reflected hNest hPos hFace hPair
  obtain ⟨hB, hNo⟩ := Finset.mem_sdiff.mp hs
  refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
  intro hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact enclosureFaceNeighborSite_avoids (E r) (W v) axis reflected hPos (hClear v) hv
  · exact hNo hu

/-- One fat chart covers the exact projected central domain outside W
and the actual foreign rectangles. No upper side-length bound is imposed
on a foreign carrier. The only endpoint-grid condition concerns the
already constructed W cells; all foreign endpoints are handled locally. -/
theorem exists_centralForeignChart_with_collars_p2mProof_a0d30c1920fa {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hWide : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWConnected : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hWNonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card ∧
      ∃ E : ι → HalfOpenLatticeBox 3, (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
        ((I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1) ∧
        (∀ r ∈ I, ∀ j,
          (B.lower j < (R r).lower j → (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          ((R r).upper j < B.upper j → (C : ℤ) ≤ (E r).upper j - (R r).upper j)) ∧
        ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
          ∃ v, A.cell v = annularGridCell (E r) (R r) c := by
  classical
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hFine : fat ≤ C := by omega
  obtain ⟨lo, hi, hlo, hhi, hRNest, hPadLower, hPadUpper, hContactLower, hContactUpper⟩ :=
    exists_boundaryControlledRegularEnclosures hC B I R hB hNest
      (fun r hr j => (hLower r hr j).imp id (fun h => by omega))
      (fun r hr j => (hUpper r hr j).imp id (fun h => by omega))
  let E (r : ι) := regularBoxEnclosure B C (lo r) (hi r)
  have hBounds (r : ι) (hr : r ∈ I) (j : Fin 3) :
      (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ) ∧ (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadUpper r hr j).2, (hPadLower r hr j).2⟩
  have hENest (r : ι) (hr : r ∈ I) : (E r).IsNestedIn B := by
    apply regularBoxEnclosure_nested_of_ordered hC B (lo r) (hi r) hB (hlo r) (hhi r)
    intro j
    have hn := hRNest r hr j
    change (E r).lower j ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧ (R r).upper j ≤ (E r).upper j at hn
    change (E r).lower j ≤ (E r).upper j
    omega
  have hEPos (r : ι) (hr : r ∈ I) (j : Fin 3) : (E r).lower j < (E r).upper j := by
    have hn := hRNest r hr j
    change (E r).lower j ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧ (R r).upper j ≤ (E r).upper j at hn
    have hi := hInner r hr j
    omega
  have hNS (r : ι) (hr : r ∈ I) : NonspanningTwo B (E r) ∧ NonspanningTwo (E r) (R r) :=
    controlled_enclosure_nonspanning_two B (R r) (E r) C hC' (hBounds r hr)
      (hLower r hr) (hUpper r hr) (hContactLower r hr) (hContactUpper r hr) (hNonspan r hr)
  have hFace (r : ι) (hr : r ∈ I) : ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis :=
    controlled_enclosure_free_face B (R r) (E r) C hC' (hBounds r hr)
      (hLower r hr) (hUpper r hr) (hContactLower r hr) (hContactUpper r hr) (hNonspan r hr)
  have hEPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1 := by
    intro r hr t ht hrt
    exact controlled_enclosures_separated (R r) (R t) (E r) (E t) C 1 (hBounds r hr) (hBounds t ht) (hPair hr ht hrt)
  have hEClear (r : ι) (hr : r ∈ I) (v : V) : (E r).SeparatedBy (W v) 1 :=
    controlled_enclosure_avoids (R r) (E r) (W v) C 1 (hBounds r hr) (hClear r hr v)
  let wholeW := Finset.univ.biUnion fun v => (W v).finsetCells
  let U := B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)
  have hUNonempty : U.Nonempty := by
    by_cases he : I = ∅
    · simpa only [U, he, Finset.biUnion_empty, Finset.union_empty] using hWNonempty
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨axis, reflected, hF⟩ := hFace r hr
      have hOuterFace : if reflected then B.lower axis < (E r).lower axis else (E r).upper axis < B.upper axis := by
        cases reflected
        · exact hF.2
        · exact hF.1
      exact ⟨_, protected_face_neighbor_mem B W I E r hr axis reflected (hENest r hr) (hEPos r hr) hOuterFace
        (fun t ht htr => hEPair hr ht (Ne.symm htr)) (hEClear r hr)⟩
  let J : Finset (V ⊕ ι) := Finset.univ.disjSum I
  let obstacle : V ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim W E
  have hCount : J.card ≤ Fintype.card V + I.card := by simp only [J, Finset.card_disjSum, Finset.card_univ, le_refl]
  have hRegular (r : V ⊕ ι) (hr : r ∈ J) : HasRegularEndpoints B C (obstacle r) := by
    cases r with
    | inl v => exact hWEndpoints v
    | inr r => exact regularBoxEnclosure_hasRegularEndpoints B C (lo r) (hi r) (hlo r) (hhi r)
  obtain ⟨levels, hLevelsCount, hAmbientEnds, hObstacleEnds, hSpacing⟩ :=
    exists_sparseRegularEndpointCuts hC B J obstacle (Fintype.card V + I.card) hCount hB hRegular
  have hObstacles : J.biUnion (fun r => (obstacle r).finsetCells) = wholeW ∪ I.biUnion (fun r => (E r).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
      cases r with
      | inl v => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hu⟩)
      | inr r => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.inr_mem_disjSum.mp hr, hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨.inl v, Finset.inl_mem_disjSum.mpr hv, hu⟩
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨.inr r, Finset.inr_mem_disjSum.mpr hr, hu⟩
  have hEq : cohortCommonExterior B J obstacle = U := by unfold cohortCommonExterior; rw [hObstacles]
  have hSet : (U : Set (Site 3)) = B.cells \ ((wholeW : Set (Site 3)) ∪ {u | ∃ r ∈ I, u ∈ (E r).cells}) := by
    ext u
    simp only [U, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  have hConnected : RegionPathConnected WireGridAdjacent (cohortCommonExterior B J obstacle : Set (Site 3)) := by
    rw [hEq, hSet]
    intro u v hu hv
    have hp := removed_region_foreign_connected B W I E hWConnected hENest hEPos (fun r hr => (hNS r hr).1)
      hEPair hEClear hu hv
    apply Relation.ReflTransGen.mono ?_ hp
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  obtain ⟨n, cells, root, hn, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B J obstacle (2 * (Fintype.card V + I.card) + 2) C
      hLevelsCount hAmbientEnds hObstacleEnds hSpacing hConnected (hEq.symm ▸ hUNonempty)
  let background : ExteriorFatChart C U := ⟨n, cells, root, hCover.trans hEq, hDisj, hWidth, hPath⟩
  obtain ⟨A, hACount, hCells⟩ := exists_attachForeignAnnuli_with_cells fat hFat C (Int.ofNat_lt.mpr hWide) B W I E R levels
    background hGrid (fun r hr => hObstacleEnds (.inr r) (Finset.inr_mem_disjSum.mpr hr)) hENest hRNest
    (fun r hr j => (Int.ofNat_le.mpr hFine).trans (hInner r hr j))
    (fun r hr j => (hPadLower r hr j).1.imp id (fun h => (Int.ofNat_le.mpr hFine).trans h))
    (fun r hr j => (hPadUpper r hr j).1.imp id (fun h => (Int.ofNat_le.mpr hFine).trans h))
    (fun r hr => (hNS r hr).2) hEPair hEClear hFace
  refine ⟨A, hACount.trans (Nat.add_le_add_right hn _), E, hRNest, hEPair, ?_, hCells⟩
  intro r hr j
  constructor
  · intro h
    exact (hContactLower r hr j).resolve_left h.ne'
  · intro h
    exact (hContactUpper r hr j).resolve_left h.ne



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_centralForeignChart_with_collars_p2mProof_a0d30c1920fa := @ContinuousRectangleTilings.exists_centralForeignChart_with_collars_p2mProof_a0d30c1920fa
