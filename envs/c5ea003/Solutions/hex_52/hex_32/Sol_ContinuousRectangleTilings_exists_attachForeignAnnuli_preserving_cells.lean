-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_attachForeignAnnuli_preserving_cells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:11:07.106725+00:00
-- url     : https://prove2.me/submissions/85b24a7c-631e-4158-aa4c-e8444251e656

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
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_32.hex_72.Thm_ContinuousRectangleTilings_ExteriorFatChart_face_of_wide_partial_interface
import Theorems.hex_a1.hex_4c.Thm_ContinuousRectangleTilings_exists_foreignAnnularChart_with_cells
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving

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

/-- A literal free enclosure face attaches the constant-size raw annulus
to its actual coarse neighbor. No raw endpoint is inserted into the
coarse cut list, and reflected lower faces use the same checked proof. -/
theorem ExteriorFatChart.attachable_foreign_patch {coarse : ℤ} {U region : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (fat : ℕ) (patch : ExteriorFatChart fat region)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ E.finsetCells)
    (hEndpoints : ∀ j, E.lower j ∈ levels j ∧ E.upper j ∈ levels j)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hSite : enclosureFaceNeighborSite E axis reflected ∈ U)
    (hWide : ((patch.count * fat : ℕ) : ℤ) < coarse)
    (hFree : ∀ x ∈ E.finsetCells, (if reflected then x axis = E.lower axis
      else x axis + 1 = E.upper axis) → x ∈ region) :
    ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) (patch.cell w) := by
  obtain ⟨v, hMeet, hWindow⟩ := A.enclosure_face_grid_neighbor levels hGrid E axis reflected hEndpoints hPos hSite
  obtain ⟨w, hContact⟩ := patch.face_of_wide_partial_interface E (A.cell v) axis reflected hFat hNested hMeet
    (fun j hj => hWide.trans_le (hWindow j hj)) hFree (hPos axis)
  exact ⟨v, w, hContact⟩

end ContinuousRectangleTilings

end

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩







end ContinuousRectangleTilings

end

/-! Attach raw foreign collars while preserving every free background receiver cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_attachForeignAnnuli_preserving_cells_p2mProof_da276216b464 {V ι : Type} [Fintype V]
    (fat : ℕ) (hFat : 0 < fat) (coarse : ℤ) (hCoarse : (27 * fat : ℕ) < coarse)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (E R : ι → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ)
    (background : ExteriorFatChart coarse (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells)))
    (hGrid : ∀ v, (background.cell v).IsGridCell levels)
    (hEndpoints : ∀ r ∈ I, ∀ j, (E r).lower j ∈ levels j ∧ (E r).upper j ∈ levels j)
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B)
    (hR : ∀ r ∈ I, (R r).IsNestedIn (E r))
    (hInner : ∀ r ∈ I, ∀ j, (fat : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j - (E r).lower j = 0 ∨
      (fat : ℤ) ≤ (R r).lower j - (E r).lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (E r).upper j - (R r).upper j = 0 ∨
      (fat : ℤ) ≤ (E r).upper j - (R r).upper j)
    (hNonspan : ∀ r ∈ I, ProjectedRodExterior.NonspanningTwo (E r) (R r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1)
    (hFace : ∀ r ∈ I, ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ background.count + 27 * I.card ∧
      (∀ v : Fin background.count, ∃ w : Fin A.count, A.cell w = background.cell v) ∧
      ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
        ∃ v, A.cell v = annularGridCell (E r) (R r) c := by
  classical
  let wholeW := Finset.univ.biUnion fun v => (W v).finsetCells
  let pieces (r : ↥I) := (E r.val).finsetCells \ (R r.val).finsetCells
  have hFat' : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have hFineCoarse : (fat : ℤ) ≤ coarse := by
    have hf := Int.natCast_nonneg fat
    push_cast at hCoarse
    omega
  have hPatch (r : ↥I) : ∃ A : ExteriorFatChart fat (pieces r), A.count ≤ 27 ∧
      ∀ c, AnnularGridValid (E r.val) (R r.val) c →
        ∃ v, A.cell v = annularGridCell (E r.val) (R r.val) c :=
    exists_foreignAnnularChart_with_cells (E r.val) (R r.val) fat hFat' (hR r.val r.property)
      (hInner r.val r.property) (hLower r.val r.property) (hUpper r.val r.property) (hNonspan r.val r.property)
  choose patch hPatchCount hPatchCells using hPatch
  have hPos (r : ι) (hr : r ∈ I) (j : Fin 3) : (E r).lower j < (E r).upper j := by
    have hn := hR r hr j
    have hi := hInner r hr j
    omega
  have hES (r : ι) (hr : r ∈ I) : (E r).finsetCells ⊆ B.finsetCells \ wholeW := by
    intro u hu
    have he := ((E r).mem_finsetCells_iff _).mp hu
    refine Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr (fun j =>
      ⟨(hNest r hr j).1.trans (he j).1, (he j).2.trans_le (hNest r hr j).2.2⟩), ?_⟩
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp ((hClear r hr v).disjoint_finsetCells (by norm_num)) hu hv
  have hRE (r : ι) (hr : r ∈ I) : (R r).finsetCells ⊆ (E r).finsetCells := by
    intro u hu
    rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hu ⊢
    intro j
    exact ⟨(hR r hr j).1.trans (hu j).1, (hu j).2.trans_le (hR r hr j).2.2⟩
  have hPairE : (I : Set ι).PairwiseDisjoint (fun r => (E r).finsetCells) := by
    intro r hr t ht hrt
    exact (hPair hr ht hrt).disjoint_finsetCells (by norm_num)
  have hOuter (r : ↥I) : Disjoint (B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)) (pieces r) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r.val, r.property, (Finset.mem_sdiff.mp hv).1⟩))
  have hLocalPair : Pairwise fun r t : ↥I => Disjoint (pieces r) (pieces t) := by
    intro r t hrt
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hPairE r.property t.property (fun h => hrt (Subtype.ext h)))
      (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1
  have hAttach (r : ↥I) : ∃ v w, FatRectangularFaceAdjacent fat (background.cell v) ((patch r).cell w) := by
    obtain ⟨axis, reflected, hF⟩ := hFace r.val r.property
    have hOuterFace : if reflected then B.lower axis < (E r.val).lower axis else (E r.val).upper axis < B.upper axis := by
      cases reflected
      · exact hF.2
      · exact hF.1
    have hSiteE := enclosureFaceNeighborSite_mem_exterior B I E r.val r.property (E r.val) rfl axis reflected
      (hNest r.val r.property) (hPos r.val r.property) hOuterFace
      (fun t ht htr => hPair r.property ht (Ne.symm htr))
    have hSite : enclosureFaceNeighborSite (E r.val) axis reflected ∈
        B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells) := by
      obtain ⟨hB, hNo⟩ := Finset.mem_sdiff.mp hSiteE
      refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
        exact enclosureFaceNeighborSite_avoids (E r.val) (W v) axis reflected (hPos r.val r.property)
          (hClear r.val r.property v) hv
      · exact hNo hu
    apply background.attachable_foreign_patch levels hGrid fat (patch r) (E r.val) axis reflected hFat
      Finset.sdiff_subset (hEndpoints r.val r.property) (hPos r.val r.property) hSite
    · have hCount := hPatchCount r
      have hm : ((patch r).count * fat : ℕ) ≤ 27 * fat := Nat.mul_le_mul_right fat hCount
      exact (Int.ofNat_le.mpr hm).trans_lt hCoarse
    · intro x hx hLayer
      apply Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      intro hRaw
      have hRawAxis := (((R r.val).mem_finsetCells_iff _).mp hRaw) axis
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hF hLayer <;> omega
  obtain ⟨A, hCount, hBackground, hCells⟩ :=
    (background.weakenFat hFineCoarse).attach_preserving pieces patch hOuter hLocalPair hAttach
  have hPieces : Finset.univ.biUnion pieces = I.biUnion fun r => (E r).finsetCells \ (R r).finsetCells := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => ⟨r.val, r.property, hr⟩,
      fun ⟨r, hr, hu⟩ => ⟨⟨r, hr⟩, hu⟩⟩
  have hRegion : (B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)) ∪ Finset.univ.biUnion pieces =
      B.finsetCells \ (wholeW ∪ I.biUnion fun r => (R r).finsetCells) := by
    rw [hPieces]
    exact protected_enclosure_partition B.finsetCells wholeW I (fun r => (E r).finsetCells)
      (fun r => (R r).finsetCells) hES hRE hPairE
  have hSum : ∑ r : ↥I, (patch r).count ≤ 27 * I.card := by
    have h := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset ↥I)) => hPatchCount r)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm] using h
  have countCast {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U) :
      (h ▸ C).count = C.count := by cases h; rfl
  refine ⟨hRegion ▸ A, ?_, ?_, ?_⟩
  · rw [countCast]
    simpa only [ExteriorFatChart.weakenFat] using hCount.trans_le (Nat.add_le_add_left hSum background.count)
  · intro v
    obtain ⟨w, hw⟩ := hBackground v
    have preserve {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U)
        (j : Fin C.count) : (h ▸ C).cell (Fin.cast (countCast h C).symm j) = C.cell j := by
      cases h
      rfl
    exact ⟨_, (preserve hRegion A w).trans hw⟩
  · intro r hr c hc
    obtain ⟨v, hv⟩ := hPatchCells ⟨r, hr⟩ c hc
    obtain ⟨w, hw⟩ := hCells ⟨r, hr⟩ v
    have preserve {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U)
        (j : Fin C.count) : (h ▸ C).cell (Fin.cast (countCast h C).symm j) = C.cell j := by
      cases h
      rfl
    exact ⟨_, (preserve hRegion A w).trans (hw.trans hv)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_attachForeignAnnuli_preserving_cells_p2mProof_da276216b464 := @ContinuousRectangleTilings.exists_attachForeignAnnuli_preserving_cells_p2mProof_da276216b464
