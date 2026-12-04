-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_insetPhaseCapGridPieces_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:41:40.42372+00:00
-- url     : https://prove2.me/submissions/02d5a3d7-38f1-46c1-8c94-791ee81ddfd6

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_b2.hex_58.Def_RectangleTilingsFixedMeshPlaneChart
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

theorem isNestedIn_of_nonempty_box_subset {d : ℕ} {B A : HalfOpenLatticeBox d}
    (hB : ∀ j, B.lower j < B.upper j) (hSub : B.finsetCells ⊆ A.finsetCells) :
    B.IsNestedIn A := by
  have hl : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
  let last : Site d := fun j => B.upper j - 1
  have hu : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => by
    have h := hB j
    change B.lower j ≤ B.upper j - 1 ∧ B.upper j - 1 < B.upper j
    omega)
  intro j
  have h := (A.mem_finsetCells_iff _).mp (hSub hu) j |>.2
  change B.upper j - 1 < A.upper j at h
  exact ⟨((A.mem_finsetCells_iff _).mp (hSub hl) j).1, (hB j).le, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar









end ContinuousRectangleTilings.StationaryColumnCollar

end

/-! Exact endpoint-grid partition of a planar cap face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open HalfOpenLatticeBox

theorem exists_boxExteriorGridCover {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (O : ι → HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ) (N fat : ℕ)
    (hCount : ∀ j, (levels j).card ≤ N)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hO : ∀ p ∈ I, ∀ j, (O p).lower j ∈ levels j ∧ (O p).upper j ∈ levels j)
    (hGap : ∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a) :
    ∃ J : Finset (HalfOpenLatticeBox d),
      J.card ≤ (N * N) ^ d ∧
      (J.biUnion HalfOpenLatticeBox.finsetCells) = B.finsetCells \ I.biUnion (fun p => (O p).finsetCells) ∧
      ((J : Set (HalfOpenLatticeBox d)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells) ∧
      (∀ C ∈ J, C.IsGridCell levels ∧ ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) := by
  classical
  let U := B.finsetCells \ I.biUnion (fun p => (O p).finsetCells)
  let J := (latticeGridBoxes levels).filter fun C => C.lower ∈ U
  have hCell (C : HalfOpenLatticeBox d) (hC : C ∈ J) : C.IsGridCell levels :=
    mem_latticeGridBoxes.mp (Finset.mem_filter.mp hC).1
  have hInside {C : HalfOpenLatticeBox d} (hC : C.IsGridCell levels) {u v : Site d}
      (hu : u ∈ C.cells) (hv : v ∈ C.cells) : u ∈ U ↔ v ∈ U := by
    have hRead (A : HalfOpenLatticeBox d) (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j) :
        u ∈ A.finsetCells ↔ v ∈ A.finsetCells := by
      rw [A.mem_finsetCells_iff, A.mem_finsetCells_iff]
      exact hC.mem_box_iff hA hu hv
    simp only [U, Finset.mem_sdiff, Finset.mem_biUnion, hRead B hB]
    exact and_congr_right (fun _ => not_congr (exists_congr (fun p =>
      and_congr_right (fun hp => hRead (O p) (hO p hp)))))
  have hRoot {C : HalfOpenLatticeBox d} (hC : C.IsGridCell levels) : C.lower ∈ C.cells :=
    fun j => ⟨le_rfl, (hC j).2.2.1⟩
  refine ⟨J, (Finset.card_filter_le _ _).trans (latticeGridBoxes_card_le levels N hCount), ?_, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨C, hC, hU⟩ := Finset.mem_biUnion.mp hu
      exact (hInside (hCell C hC) (hRoot (hCell C hC)) ((C.mem_finsetCells_iff _).mp hU)).mp
        (Finset.mem_filter.mp hC).2
    · intro hu
      have h := (B.mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1
      obtain ⟨C, hC, hOwn⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels u
        (fun j => ⟨B.lower j, (hB j).1, (h j).1⟩)
        (fun j => ⟨B.upper j, (hB j).2, (h j).2⟩)
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_latticeGridBoxes.mpr hC,
        (hInside hC hOwn (hRoot hC)).mp hu⟩, (C.mem_finsetCells_iff _).mpr hOwn⟩
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    exact hne ((hCell C hC).eq_of_common_site (hCell D hD) ((C.mem_finsetCells_iff _).mp h1)
      ((D.mem_finsetCells_iff _).mp h2))
  · intro C hC
    exact ⟨hCell C hC, fun j =>
      hGap j _ _ (hCell C hC j).1 (hCell C hC j).2.1 (hCell C hC j).2.2.1⟩

end ContinuousRectangleTilings

end

/-! A common fixed residue grid in the interior is compatible with
arbitrary literal ambient walls. Only the first and last actual cut
gaps need their fixed minimum clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ContinuousRectangleTilings

theorem fixedGridWallCuts_gap (mesh : ℕ) (lo hi phase : ℤ) (levels : Finset ℤ)
    (hSpan : (mesh : ℤ) ≤ hi - lo)
    (hTag : ∀ x ∈ levels, x = lo ∨ x = hi ∨
      lo + (mesh : ℤ) ≤ x ∧ x + (mesh : ℤ) ≤ hi ∧ x ≡ phase [ZMOD (mesh : ℤ)]) :
    ∀ x y, x ∈ levels → y ∈ levels → x < y → (mesh : ℤ) ≤ y - x := by
  intro x y hx hy hxy
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  rcases hTag x hx with rfl | rfl | ⟨hxl, hxu, hxp⟩ <;>
    rcases hTag y hy with rfl | rfl | ⟨hyl, hyu, hyp⟩
  all_goals first | omega | exact Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (hxp.trans hyp.symm))



end ContinuousRectangleTilings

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

theorem wallTrimmedGridCuts_gap (lo hi phase : ℤ) (mesh : ℕ) (hSpan : (mesh : ℤ) ≤ hi - lo) :
    ∀ x y, x ∈ wallTrimmedGridCuts lo hi phase mesh → y ∈ wallTrimmedGridCuts lo hi phase mesh →
      x < y → (mesh : ℤ) ≤ y - x := by
  apply fixedGridWallCuts_gap mesh lo hi phase _ hSpan
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inl rfl)
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  exact Or.inr (Or.inr ⟨hl, by omega, hPhase⟩)





end ContinuousRectangleTilings

end

/-! The native cap geometry sees whole padded faces only. Ports with a
different normal stay inside the central window. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem wallTrimmedGridCut_phase_of_inside (lo hi phase q : ℤ) (mesh : ℕ)
    (hq : q ∈ wallTrimmedGridCuts lo hi phase mesh) (hLower : lo < q) (hUpper : q < hi) :
    q ≡ phase [ZMOD (mesh : ℤ)] := by
  rcases Finset.mem_insert.mp hq with he | hq
  · exact (hLower.ne he.symm).elim
  rcases Finset.mem_insert.mp hq with he | hq
  · exact (hUpper.ne he).elim
  exact (Finset.mem_filter.mp hq).2



end ContinuousRectangleTilings

end

/-! Coalesce the near-wall intervals using existing fine phase cuts. Every
uncovered cap corner then has an entire fine-grid interval inside the
aligned inner base in each lateral coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem insetPhaseCapCuts_inner (A B : HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ) (j : Fin 2)
    (hInset : (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j)
    (hPhase : B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)])
    (hWidth : ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) :
    B.lower j + (mesh : ℤ) ∈ insetPhaseCapCuts A B phase mesh j ∧
      B.upper j - (mesh : ℤ) ∈ insetPhaseCapCuts A B phase mesh j := by
  have hStep : (mesh : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hl : B.lower j + (mesh : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    simpa only [add_zero] using hPhase.1.add hStep
  have hu : B.upper j - (mesh : ℤ) ≡ phase j [ZMOD (mesh : ℤ)] := by
    simpa only [sub_zero] using hPhase.2.sub hStep
  have hM : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  push_cast at hWidth
  constructor
  · refine Finset.mem_filter.mpr ⟨?_, Or.inr (Or.inr ⟨le_rfl, by omega⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hl⟩))
  · refine Finset.mem_filter.mpr ⟨?_, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu⟩))



private theorem wallCorner_count_le (A : HalfOpenLatticeBox 2)
    (G : Finset (HalfOpenLatticeBox 2))
    (hCorner : ∀ C ∈ G, HitsBothWalls A C)
    (hPos : ∀ C ∈ G, ∀ j, C.lower j < C.upper j)
    (hPair : (G : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells) :
    G.card ≤ 4 := by
  let key (C : HalfOpenLatticeBox 2) (j : Fin 2) := decide (C.lower j = A.lower j)
  have inj : Set.InjOn key (G : Set (HalfOpenLatticeBox 2)) := by
    intro C hC D hD he
    let x : Site 2 := fun j => if key C j then A.lower j else A.upper j - 1
    have hit (Q : HalfOpenLatticeBox 2) (hq : Q ∈ G) (hKey : key Q = key C) : x ∈ Q.finsetCells := by
      apply (Q.mem_finsetCells_iff x).mpr
      intro j
      have h := hPos Q hq j
      have hw := hCorner Q hq j
      dsimp only [x]
      rw [← hKey]
      by_cases hl : Q.lower j = A.lower j
      · simp only [key, decide_eq_true hl, if_true]
        omega
      · have hu := hw.resolve_left hl
        simp only [key, decide_eq_false hl, Bool.false_eq_true, if_false]
        omega
    by_contra hn
    exact Finset.disjoint_left.mp (hPair hC hD hn) (hit C hC rfl) (hit D hD he.symm)
  have h := Finset.card_le_card_of_injOn key (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inj
  simpa using h

theorem TwoAxisCondition.exists_insetPhaseCapGridPieces_three_p2mProof_aa3d2c0e6430 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (A B : HalfOpenLatticeBox 2) (I : Finset ι)
      (reserve : ι → HalfOpenLatticeBox 2) (phase : Site 2) (mesh : ℕ),
    let levels := insetPhaseCapCuts A B phase mesh
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) →
    (∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ∀ j, (reserve i).lower j ∈ levels j ∧ (reserve i).upper j ∈ levels j) →
    ∀ start : ℤ, ∀ height : ℕ, minimum ≤ height →
    ∃ ordinary corners : Finset (HalfOpenLatticeBox 2), corners.card ≤ 4 ∧
      (∀ C ∈ corners, C.IsGridCell levels ∧
        (∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
          (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ)) ∧
        ∃ F : HalfOpenLatticeBox 2, F.IsNestedIn C ∧ F.IsNestedIn B ∧
          ∀ j, F.upper j - F.lower j = (mesh : ℤ)) ∧
      let prism := fun C => (tailPrismBox start height C).finsetCells
      (↑(ordinary ∪ corners) : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism ∧
      Disjoint ordinary corners ∧
      ((ordinary ∪ corners).biUnion prism) = prism A \ I.biUnion (fun i => prism (reserve i)) ∧
      FiniteRegionTiling P (ordinary.biUnion prism) := by
  obtain ⟨minimum, fill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨minimum, ?_⟩
  intro ι A B I reserve phase mesh levels hMesh hMin hPeriod hInset hNear hPhase hWidth hReserve start height hHeight
  let N := Finset.univ.sup (fun j : Fin 2 => (levels j).card)
  have hN (j : Fin 2) : (levels j).card ≤ N :=
    Finset.le_sup (f := fun k => (levels k).card) (Finset.mem_univ j)
  have hWalls (j : Fin 2) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j :=
    ⟨Finset.mem_filter.mpr ⟨(wallTrimmedGridCuts_walls _ _ _ _).1, Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨(wallTrimmedGridCuts_walls _ _ _ _).2, Or.inr (Or.inl rfl)⟩⟩
  have hGap (j : Fin 2) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x := by
    intro x y hx hy hxy
    apply wallTrimmedGridCuts_gap (A.lower j) (A.upper j) (phase j) mesh _
      x y (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    have h := hInset j
    have hw := hWidth j
    push_cast at hw
    omega
  obtain ⟨G, _, hCover, hPair, hCells⟩ := exists_boxExteriorGridCover A I reserve levels N mesh hN hWalls hReserve hGap
  let ordinary := G.filter (fun C => ¬ HitsBothWalls A C)
  let corners := G.filter (HitsBothWalls A)
  let prism := fun C : HalfOpenLatticeBox 2 => (tailPrismBox start height C).finsetCells
  have hUnion : ordinary ∪ corners = G := by
    ext C
    by_cases hC : HitsBothWalls A C <;> simp [ordinary, corners, hC]
  have hDistinct : Disjoint ordinary corners := Finset.disjoint_left.mpr (fun C ho hc =>
    (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hc).2)
  have hCornerSub : corners ⊆ G := Finset.filter_subset _ _
  have hOrdSub : ordinary ⊆ G := Finset.filter_subset _ _
  have hPairPrism : (G : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint prism := by
    intro C hc D hd hn
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox start height C).finsetCells at hu
    change u ∈ (tailPrismBox start height D).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu hv
    exact Finset.disjoint_left.mp (hPair hc hd hn) hu.2.2 hv.2.2
  have hNest (C : HalfOpenLatticeBox 2) (hc : C ∈ G) : C.IsNestedIn A := by
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset (fun j => ((hCells C hc).1 j).2.2.1)
    intro u hu
    have hg := Finset.mem_biUnion.mpr ⟨C, hc, hu⟩
    rw [hCover] at hg
    exact (Finset.mem_sdiff.mp hg).1
  have hExact : G.biUnion prism = prism A \ I.biUnion (fun i => prism (reserve i)) := by
    have hMem (C : HalfOpenLatticeBox 2) (u : Site 3) : u ∈ prism C ↔
        start ≤ u 0 ∧ u 0 < start + (height : ℤ) ∧ (fun j => u j.succ) ∈ C.finsetCells := by
      unfold prism
      rw [← tailPrismCells_box, mem_tailPrismCells]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, hMem]
    have h := Finset.ext_iff.mp hCover (fun j : Fin 2 => u j.succ)
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at h
    constructor
    · rintro ⟨C, hc, hL, hU, hu⟩
      obtain ⟨hb, hv⟩ := h.mp ⟨C, hc, hu⟩
      exact ⟨⟨hL, hU, hb⟩, fun ⟨i, hi, _, _, hui⟩ => hv ⟨i, hi, hui⟩⟩
    · rintro ⟨⟨hL, hU, hb⟩, hv⟩
      obtain ⟨C, hc, hu⟩ := h.mpr ⟨hb, fun ⟨i, hi, hui⟩ => hv ⟨i, hi, hL, hU, hui⟩⟩
      exact ⟨C, hc, hL, hU, hu⟩
  refine ⟨ordinary, corners, wallCorner_count_le A corners (fun C hc => (Finset.mem_filter.mp hc).2)
    (fun C hc j => ((hCells C (hCornerSub hc)).1 j).2.2.1)
    (fun _ hc _ hd hn => hPair (hCornerSub hc) (hCornerSub hd) hn), ?_,
    hUnion.symm ▸ hPairPrism, hDistinct, hUnion.symm ▸ hExact, ?_⟩
  · intro C hc
    have hCell := (hCells C (hCornerSub hc)).1
    have hCorner := (Finset.mem_filter.mp hc).2
    have hS (j : Fin 2) :
        C.lower j = A.lower j ∧ C.upper j = B.lower j + (mesh : ℤ) ∨
        C.upper j = A.upper j ∧ C.lower j = B.upper j - (mesh : ℤ) := by
      have hInner := insetPhaseCapCuts_inner A B phase mesh j (hInset j) (hPhase j) (hWidth j)
      have hw := hWidth j
      have hGapWalls := hInset j
      have hwC := (hCell j).2.2.1
      have hPos : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMesh
      push_cast at hw
      rcases hCorner j with hl | hu
      · have hb : C.upper j ≤ B.lower j + (mesh : ℤ) := by
          rcases hCell.level_outside hInner.1 with ho | ho <;> omega
        have hUp := (Finset.mem_filter.mp (hCell j).2.1).2
        rcases hUp with hUp | hUp | hUp <;> first | exact Or.inl ⟨hl, by omega⟩ | omega
      · have hb : B.upper j - (mesh : ℤ) ≤ C.lower j := by
          rcases hCell.level_outside hInner.2 with ho | ho <;> omega
        have hLo := (Finset.mem_filter.mp (hCell j).1).2
        rcases hLo with hLo | hLo | hLo <;> first | exact Or.inr ⟨hu, by omega⟩ | omega
    have hF (j : Fin 2) : ∃ u : ℤ,
        C.lower j ≤ u ∧ B.lower j ≤ u ∧ u + (mesh : ℤ) ≤ C.upper j ∧ u + (mesh : ℤ) ≤ B.upper j := by
      have hW := hWidth j
      have hI := hInset j
      push_cast at hW
      rcases hS j with h | h
      · exact ⟨B.lower j, by omega, le_rfl, h.2.ge, by omega⟩
      · exact ⟨B.upper j - (mesh : ℤ), h.2.le, by omega, by omega, by omega⟩
    choose lo hLC hLB hUC hUB using hF
    let F : HalfOpenLatticeBox 2 := ⟨lo, fun j => lo j + (mesh : ℤ)⟩
    refine ⟨hCell, fun j => ⟨hCorner j, (hCells C (hCornerSub hc)).2 j, ?_⟩,
      F, fun j => ⟨hLC j, le_add_of_nonneg_right (Int.natCast_nonneg _), hUC j⟩,
      fun j => ⟨hLB j, le_add_of_nonneg_right (Int.natCast_nonneg _), hUB j⟩, fun j => by simp [F]⟩
    have h := hNear j
    push_cast at h ⊢
    rcases hS j with ⟨hl, hu⟩ | ⟨hu, hl⟩ <;> omega
  apply FiniteRegionTiling.biUnion ordinary prism
    (fun _ hc _ hd hn => hPairPrism (hOrdSub hc) (hOrdSub hd) hn)
  intro C hc
  have hn := hNest C (hOrdSub hc)
  obtain ⟨j, hj⟩ : ∃ j, C.lower j ≠ A.lower j ∧ C.upper j ≠ A.upper j := by
    have h := (Finset.mem_filter.mp hc).2
    unfold HitsBothWalls at h
    push Not at h
    exact h
  have hGrid := (hCells C (hOrdSub hc)).1
  have hLo := (hGrid j).2.2.1
  have hPL := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (Finset.mem_filter.mp (hGrid j).1).1
    ((hn j).1.lt_of_ne (Ne.symm hj.1)) (hLo.trans_le (hn j).2.2)
  have hPU := wallTrimmedGridCut_phase_of_inside _ _ _ _ _ (Finset.mem_filter.mp (hGrid j).2.1).1
    ((hn j).1.trans_lt hLo) ((hn j).2.2.lt_of_ne hj.2)
  have hDiv : (M : ℤ) ∣ C.upper j - C.lower j :=
    (Int.natCast_dvd_natCast.mpr hPeriod).trans (Int.modEq_iff_dvd.mp (hPL.trans hPU.symm))
  apply fill _ ?_ ⟨j.succ, hDiv⟩
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · change (minimum : ℤ) ≤ (start + (height : ℤ)) - start
    simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr hHeight)
  · exact (Int.ofNat_le.mpr hMin).trans ((hCells C (hOrdSub hc)).2 i)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_insetPhaseCapGridPieces_three_p2mProof_aa3d2c0e6430 := @ContinuousRectangleTilings.TwoAxisCondition.exists_insetPhaseCapGridPieces_three_p2mProof_aa3d2c0e6430
