-- Prove2me | solution 1 for ContinuousRectangleTilings.SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:07:06.949142+00:00
-- url     : https://prove2.me/submissions/10ccb0c0-2c9d-41b6-9598-804480759da5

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_b2.hex_58.Def_RectangleTilingsFixedMeshPlaneChart
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Theorems.hex_0e.hex_11.Thm_ContinuousRectangleTilings_PeriodicMovieClip_singleMove_movieFirstEndpoints
import Theorems.hex_f9.hex_b7.Thm_ContinuousRectangleTilings_actualNativeExterior_removeContinuingRods

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]















end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

theorem reindexRegion_union (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U ∪ V) = reindexRegion e U ∪ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_union]







theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ





end ContinuousRectangleTilings

end

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings





theorem phaseLateralEquiv_spec (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) (j : Fin 2) :
    movie.succAbove (axis.succAbove (phaseLateralEquiv movie axis e hMovie j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
  (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec



theorem projected_stationary_phase_movieFirst (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e =
      tailPrismBox time height (phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie)) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e 0)) = time
      rw [hMovie, extrudedBox_normal_lower]
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e k.succ)) =
        B.lower (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_lower]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e 0)) = time + (height : ℤ)
      rw [hMovie, extrudedBox_normal_upper]
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e k.succ)) =
        B.upper (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_upper]



end ContinuousRectangleTilings

end

/-! A Cartesian plane endpoint atlas with fixed mesh clearance and any
finite number of aligned rectangular ribs. The mesh is an input, never
chosen from the number of cells. Every retained cell has the literal
whole movie interval. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem fullHeightPlaneLevels_movie {time : ℤ} {height : ℕ} {lateral : Fin 2 → Finset ℤ}
    {B : HalfOpenLatticeBox 3} (hGrid : B.IsGridCell (fullHeightPlaneLevels time height lateral)) :
    B.lower 0 = time ∧ B.upper 0 = time + (height : ℤ) := by
  obtain ⟨hl, hu, hlt, _⟩ := hGrid 0
  simp only [fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hl hu
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega







end ContinuousRectangleTilings

end

/-! Retain literal bounded endpoint windows inside one actual free
plane-grid cell. Grid avoidance is stated on the unchanged window; no
new placement or movement of an old input is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ExteriorFatChart.planeWindow_owner
    {mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart (mesh : ℤ) region) (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (T : HalfOpenLatticeBox 2) (margin : ℕ)
    (hPos : ∀ j, T.lower j < T.upper j)
    (hSeed : Fin.cons time T.lower ∈ region)
    (hAvoid : ∀ j q, q ∈ lateral j →
      q ≤ T.lower j - (margin : ℤ) ∨ T.upper j + (margin : ℤ) ≤ q) :
    ∃ v, T.IsNestedIn (tailLatticeBox (A.cell v)) ∧
      ∀ j, (margin : ℤ) ≤ T.lower j - (A.cell v).lower j.succ ∧
        (margin : ℤ) ≤ (A.cell v).upper j.succ - T.upper j := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hSeed)
  have hMargin : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  have bounds (j : Fin 2) : (margin : ℤ) ≤ T.lower j - (A.cell v).lower j.succ ∧
      (margin : ℤ) ≤ (A.cell v).upper j.succ - T.upper j := by
    have hAt := ((A.cell v).mem_finsetCells_iff _).mp hv j.succ
    change (A.cell v).lower j.succ ≤ T.lower j ∧ T.lower j < (A.cell v).upper j.succ at hAt
    have hL := (hGrid v j.succ).1
    have hU := (hGrid v j.succ).2.1
    change (A.cell v).lower j.succ ∈ lateral j at hL
    change (A.cell v).upper j.succ ∈ lateral j at hU
    have hp := hPos j
    rcases hAvoid j _ hL with hl | hl
    · rcases hAvoid j _ hU with hu | hu <;> omega
    · omega
  refine ⟨v, ?_, bounds⟩
  intro j
  have hm := bounds j
  have hp := hPos j
  change (A.cell v).lower j.succ ≤ T.lower j ∧ T.lower j ≤ T.upper j ∧ T.upper j ≤ (A.cell v).upper j.succ
  omega

theorem ExteriorFatChart.literalEndpointWindow_owner
    {mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart (mesh : ℤ) region) (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (R : HalfOpenLatticeBox 3) (margin : ℕ)
    (hNormal : time ≤ R.lower 0 ∧ R.lower 0 ≤ R.upper 0 ∧ R.upper 0 ≤ time + (height : ℤ))
    (hPos : ∀ j : Fin 2, R.lower j.succ < R.upper j.succ)
    (hSeed : Fin.cons time (tailLatticeBox R).lower ∈ region)
    (hAvoid : ∀ j : Fin 2, ∀ q, q ∈ lateral j →
      q ≤ R.lower j.succ - (margin : ℤ) ∨ R.upper j.succ + (margin : ℤ) ≤ q) :
    ∃ v, R.IsNestedIn (A.cell v) ∧
      ∀ j : Fin 2, (margin : ℤ) ≤ R.lower j.succ - (A.cell v).lower j.succ ∧
        (margin : ℤ) ≤ (A.cell v).upper j.succ - R.upper j.succ := by
  obtain ⟨v, hNested, hMargins⟩ := A.planeWindow_owner lateral hGrid (tailLatticeBox R) margin hPos hSeed hAvoid
  refine ⟨v, ?_, hMargins⟩
  intro j
  refine Fin.cases ?_ (fun k => hNested k) j
  obtain ⟨hl, hu⟩ := fullHeightPlaneLevels_movie (hGrid v)
  rw [hl, hu]
  exact hNormal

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

/-! The fixed grid accepts an actual connected exterior of an arbitrary
literal obstacle union. Adjacent or overlapping native primitives need
no artificial pairwise separation. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_fixedGapPlaneChart_of_connected {ι : Type}
    (mesh height : ℕ) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (lateral : Fin 2 → Finset ℤ)
    (hWall : ∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j)
    (hRib : ∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j)
    (hGap : ∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x)
    (hConnected : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p)) : Set (Site 3)))
    (hNE : (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))).Nonempty) :
    ∃ A : ExteriorFatChart (mesh : ℤ)
      (cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))),
      (∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral)) ∧
      ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) := by
  let levels := fullHeightPlaneLevels time height lateral
  have hAmbient (j : Fin 3) : (tailPrismBox time height B).lower j ∈ levels j ∧
      (tailPrismBox time height B).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hWall k) j
    simp [levels, fullHeightPlaneLevels, tailPrismBox]
  have hObstacle (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (tailPrismBox time height (rib p)).lower j ∈ levels j ∧
      (tailPrismBox time height (rib p)).upper j ∈ levels j := by
    refine Fin.cases ?_ (fun k => hRib p hp k) j
    simp [levels, fullHeightPlaneLevels, tailPrismBox]
  have hCutGap (j : Fin 3) : ∀ x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x := by
    refine Fin.cases ?_ (fun k => hGap k) j
    intro x y hx hy hxy
    simp only [levels, fullHeightPlaneLevels, Fin.cases_zero, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hh := Int.ofNat_le.mpr hHeight
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  let count := Finset.univ.sup fun j : Fin 3 => (levels j).card
  have hCount (j : Fin 3) : (levels j).card ≤ count :=
    Finset.le_sup (f := fun j : Fin 3 => (levels j).card) (Finset.mem_univ j)
  obtain ⟨n, cell, root, _, hCover, hDisjoint, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels _ I _ count mesh hCount hAmbient hObstacle hCutGap hConnected hNE
  exact ⟨⟨n, cell, root, hCover, hDisjoint, hWidth, hPath⟩,
    hGrid, fun v => fullHeightPlaneLevels_movie (hGrid v)⟩

end ContinuousRectangleTilings

end

/-! Original protected source guards survive on an actual common active
normal slice. A guard cannot be witnessed solely in the deleted axis
when both literal source intervals contain the same slice coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem HalfOpenLatticeBox.SeparatedBy.projected_of_common_coordinate
    {n : ℕ} {A B : HalfOpenLatticeBox (n + 1)} {normal : Fin (n + 1)} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower normal ≤ z ∧ z < A.upper normal)
    (hB : B.lower normal ≤ z ∧ z < B.upper normal) :
    (dropLatticeBoxCoordinate A normal).SeparatedBy (dropLatticeBoxCoordinate B normal) gap := by
  obtain ⟨k, hk⟩ := h
  have hNe : k ≠ normal := by
    intro hkn
    subst k
    rcases hk with hk | hk <;> omega
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hk⟩











end ContinuousRectangleTilings

end

/-! Exact late frame guards on a common actual normal slice. Projection
and coordinate ordering preserve the supplied physical guard; they do
not enlarge an early source separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.phaseLateral_of_common_axis
    {A B : HalfOpenLatticeBox 3} {axis : Fin 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower axis ≤ z ∧ z < A.upper axis)
    (hB : B.lower axis ≤ z ∧ z < B.upper axis) (f : Fin 2 ≃ Fin 2) :
    (phaseLateralBox A axis f).SeparatedBy (phaseLateralBox B axis f) gap := by
  exact (h.projected_of_common_coordinate hGap z hA hB).reindex f

theorem phaseLateralBox_eq_stationary_tail (movie : Fin 4) (axis : Fin 3)
    (e : Fin 3 ≃ Fin 3) (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    tailLatticeBox ((projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e) =
      phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie) := by
  rw [projected_stationary_phase_movieFirst movie axis e hMovie time height B]
  rfl



end ContinuousRectangleTilings

/-! Actual W/E masks and unchanged endpoint boxes supply the one-move
geometry. All chart and owner indices are constructed; normal fits,
widths, source separation and literal grid avoidance remain physical data. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actualSingleMove_stationaryMask_movieFirst {ι ρ : Type}
    (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (A : HalfOpenLatticeBox 3)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) :
    let target := movie.succAbove axis
    let f := phaseLateralEquiv movie axis e hMovie
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let rib := Sum.elim (fun p => phaseLateralBox (W p) axis f) (fun p => phaseLateralBox (E p) axis f)
    reindexRegion e ((projectedLatticeBox (extrudedBox movie time height A) target).finsetCells \
      ((I.biUnion fun p => lateral (W p)) ∪ J.biUnion (fun p => lateral (E p)))) =
      cohortCommonExterior (tailPrismBox time height (phaseLateralBox A axis f)) (I.disjSum J)
        (fun p => tailPrismBox time height (rib p)) := by
  intro target f lateral rib
  have hProjected (B : HalfOpenLatticeBox 3) : reindexRegion e (lateral B) =
      (tailPrismBox time height (phaseLateralBox B axis f)).finsetCells := by
    rw [show lateral B = (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells from rfl,
      ← HalfOpenLatticeBox.reindex_finsetCells, projected_stationary_phase_movieFirst movie axis e hMovie]
  rw [reindexRegion_sdiff, reindexRegion_union, reindexRegion_biUnion, reindexRegion_biUnion]
  change reindexRegion e (lateral A) \ _ = _
  rw [hProjected]
  simp_rw [hProjected]
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_disjSum]
  constructor
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hp⟩
    · exact hNo (Or.inl ⟨q, hq, hp⟩)
    · exact hNo (Or.inr ⟨q, hq, hp⟩)
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact hNo ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact hNo ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, hu⟩

theorem singleMoveBlockGeometry_of_planeChart
    {minimum bound gap depth mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (hMinimum : 0 < minimum) (A : ExteriorFatChart (mesh : ℤ) region)
    (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (input output : HalfOpenLatticeBox 3) (active : Prop)
    (hSep : input.SeparatedBy output (gap : ℤ))
    (hEndpoint : ∀ b : Bool, active → let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      Fin.cons time (tailLatticeBox H).lower ∈ region ∧
      ∀ j : Fin 2, ∀ q, q ∈ lateral j →
        q ≤ H.lower j.succ - (depth : ℤ) ∨ H.upper j.succ + (depth : ℤ) ≤ q) :
    Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height region input output active) := by
  classical
  let H (b : Bool) := if b then output else input
  have hFull (v : Fin A.count) : (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) :=
    fullHeightPlaneLevels_movie (hGrid v)
  have hOwner (b : Bool) (ha : active) : ∃ v, (H b).IsNestedIn (A.cell v) ∧
      ∀ j : Fin 2, (depth : ℤ) ≤ (H b).lower j.succ - (A.cell v).lower j.succ ∧
        (depth : ℤ) ≤ (A.cell v).upper j.succ - (H b).upper j.succ := by
    obtain ⟨hNormal, hWidths, _, hSeed, hAvoid⟩ := hEndpoint b ha
    exact A.literalEndpointWindow_owner lateral hGrid (H b) depth hNormal
      (fun j => by
        have hw := (hWidths j.succ).1
        change (minimum : ℤ) ≤ (H b).upper j.succ - (H b).lower j.succ at hw
        have hm := Int.natCast_pos.mpr hMinimum
        omega) hSeed hAvoid
  let owner (b : Bool) : Fin A.count := if ha : active then (hOwner b ha).choose else A.root
  have hOwnerData (b : Bool) (ha : active) : (H b).IsNestedIn (A.cell (owner b)) ∧
      ∀ j : Fin 2, (depth : ℤ) ≤ (H b).lower j.succ - (A.cell (owner b)).lower j.succ ∧
        (depth : ℤ) ≤ (A.cell (owner b)).upper j.succ - (H b).upper j.succ := by
    simpa only [owner, dif_pos ha] using (hOwner b ha).choose_spec
  refine ⟨{
    chart := A
    start := owner false
    finish := owner true
    full := hFull
    terminalSep := hSep
    terminal := ?_
  }⟩
  intro b ha B H'
  have hIndex : (if b then owner true else owner false) = owner b := by cases b <;> rfl
  have hB : B = A.cell (owner b) := congrArg A.cell hIndex
  have hH : H' = H b := rfl
  rw [hB, hH]
  obtain ⟨hn, hw, ht, _⟩ := hEndpoint b ha
  refine ⟨(hOwnerData b ha).1, hw, ?_, ?_⟩
  · rw [(hFull _).1, (hFull _).2]
    exact ht
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have hm := (hOwnerData b ha).2 k
    exact ⟨by omega, by omega⟩



end ContinuousRectangleTilings

end

/-! Derive the free endpoint owner seeds from the actual original source
footprint on a common active normal slice. Full-height chart seeds are
independent of the endpoint's literal movie time. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem phaseLateral_source_lower_free {ι : Type}
    (A source : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (z : ℤ)
    (hNest : source.IsNestedIn A)
    (hSource : source.lower axis ≤ z ∧ z < source.upper axis)
    (hSourcePos : ∀ j ≠ axis, source.lower j < source.upper j)
    (hActive : ∀ p ∈ I, (obstacle p).lower axis ≤ z ∧ z < (obstacle p).upper axis)
    (hDisjoint : ∀ p ∈ I, Disjoint source.finsetCells (obstacle p).finsetCells) :
    (phaseLateralBox source axis f).lower ∈ (phaseLateralBox A axis f).finsetCells \
      I.biUnion (fun p => (phaseLateralBox (obstacle p) axis f).finsetCells) := by
  let u := Function.update source.lower axis z
  have hU : u ∈ source.finsetCells := by
    apply (source.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      simpa only [u, Function.update_self] using hSource
    · simp only [u, Function.update_of_ne hj]
      exact ⟨le_rfl, hSourcePos j hj⟩
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · apply ((phaseLateralBox A axis f).mem_finsetCells_iff _).mpr
    intro j
    have h := (hNest (axis.succAbove (f j)))
    have hp := hSourcePos (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
    exact ⟨h.1, hp.trans_le h.2.2⟩
  · intro h
    obtain ⟨p, hp, hIn⟩ := Finset.mem_biUnion.mp h
    have hV : u ∈ (obstacle p).finsetCells := by
      apply ((obstacle p).mem_finsetCells_iff _).mpr
      intro j
      by_cases hj : j = axis
      · subst j
        simpa only [u, Function.update_self] using hActive p hp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        have hv := ((phaseLateralBox (obstacle p) axis f).mem_finsetCells_iff _).mp hIn (f.symm k)
        change (obstacle p).lower (axis.succAbove (f (f.symm k))) ≤ source.lower (axis.succAbove (f (f.symm k))) ∧
          source.lower (axis.succAbove (f (f.symm k))) < (obstacle p).upper (axis.succAbove (f (f.symm k))) at hv
        simpa only [f.apply_symm_apply, u, Function.update_of_ne (Fin.succAbove_ne _ _)] using hv
    exact Finset.disjoint_left.mp (hDisjoint p hp) hU hV

theorem fullHeightPlane_seed_of_lateral_free {ι : Type}
    (time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2)
    (u : Site 2) (hU : u ∈ B.finsetCells \ I.biUnion (fun p => (rib p).finsetCells)) :
    Fin.cons time u ∈ cohortCommonExterior (tailPrismBox time height B) I
      (fun p => tailPrismBox time height (rib p)) := by
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ _).mpr ⟨le_rfl,
      by simpa only [Fin.cons_zero] using (lt_add_of_pos_right time (Int.natCast_pos.mpr hHeight)),
      (Finset.mem_sdiff.mp hU).1⟩
  · intro h
    obtain ⟨p, hp, hIn⟩ := Finset.mem_biUnion.mp h
    change Fin.cons time u ∈ (tailPrismBox time height (rib p)).finsetCells at hIn
    rw [← tailPrismCells_box] at hIn
    exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_biUnion.mpr
      ⟨p, hp, ((mem_tailPrismCells _ _ _ _).mp hIn).2.2⟩)

theorem actualSingleMove_endpoint_seed {ι : Type}
    (A source : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (z time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hNest : source.IsNestedIn A)
    (hSource : source.lower axis ≤ z ∧ z < source.upper axis)
    (hSourcePos : ∀ j ≠ axis, source.lower j < source.upper j)
    (hActive : ∀ p ∈ I, (obstacle p).lower axis ≤ z ∧ z < (obstacle p).upper axis)
    (hDisjoint : ∀ p ∈ I, Disjoint source.finsetCells (obstacle p).finsetCells) :
    Fin.cons time (phaseLateralBox source axis f).lower ∈
      cohortCommonExterior (tailPrismBox time height (phaseLateralBox A axis f)) I
        (fun p => tailPrismBox time height (phaseLateralBox (obstacle p) axis f)) :=
  fullHeightPlane_seed_of_lateral_free time height hHeight _ I _ _
    (phaseLateral_source_lower_free A source I obstacle axis f z hNest hSource hSourcePos hActive hDisjoint)

end ContinuousRectangleTilings

end

/-! Preserve an arbitrary actual connected native obstacle union while
adding the separated continuing rods. The resulting fixed-grid atlas
has no separation requirement among adjacent native primitives. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem cohortCommonExterior_disjSum {ι κ : Type}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (E : κ → HalfOpenLatticeBox 3) :
    cohortCommonExterior B (I.disjSum J) (Sum.elim W E) =
      B.finsetCells \ ((I.biUnion fun p => (W p).finsetCells) ∪ J.biUnion (fun p => (E p).finsetCells)) := by
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_disjSum]
  constructor
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact hNo ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact hNo ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, hu⟩
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hp⟩
    · exact hNo (Or.inl ⟨q, hq, hp⟩)
    · exact hNo (Or.inr ⟨q, hq, hp⟩)

theorem exists_mixedNativePlaneGridChart {ι κ : Type}
    (mesh height : ℕ) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (W : ι → HalfOpenLatticeBox 2)
    (J : Finset κ) (E : κ → HalfOpenLatticeBox 2) (lateral : Fin 2 → Finset ℤ) :
    let ambient := tailPrismBox time height B
    let native := fun p => tailPrismBox time height (W p)
    let foreign := fun p => tailPrismBox time height (E p)
    let region := ambient.finsetCells \ ((I.biUnion fun p => (native p).finsetCells) ∪ J.biUnion (fun p => (foreign p).finsetCells))
    RegionPathConnected LatticeUnitAdjacent (ambient.cells \ ((I.biUnion fun p => (native p).finsetCells) : Set (Site 3))) →
    (ambient.finsetCells \ I.biUnion (fun p => (native p).finsetCells)).Nonempty →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient) →
    (∀ p ∈ J, ∀ j, (foreign p).lower j < (foreign p).upper j) →
    (∀ p ∈ J, ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set κ).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (foreign p).SeparatedBy (native q) 1) →
    (∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j) →
    (∀ p ∈ I, ∀ j, (W p).lower j ∈ lateral j ∧ (W p).upper j ∈ lateral j) →
    (∀ p ∈ J, ∀ j, (E p).lower j ∈ lateral j ∧ (E p).upper j ∈ lateral j) →
    (∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x) →
    ∃ A : ExteriorFatChart (mesh : ℤ) region,
      (∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral)) ∧
      ∀ v, (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) := by
  intro ambient native foreign region hNativePath hNativeNE hNest hPos hNS hPair hClear hWall hWGrid hEGrid hGap
  obtain ⟨hConnected, hNE⟩ := actualNativeExterior_removeContinuingRods ambient I native J foreign
    hNativePath hNativeNE hNest hPos hNS hPair hClear
  have hRead : cohortCommonExterior ambient (I.disjSum J) (Sum.elim native foreign) = region :=
    cohortCommonExterior_disjSum ambient I native J foreign
  have hRegionSet : (region : Set (Site 3)) = ambient.cells \
      ((I.biUnion (fun p => (native p).finsetCells) ∪ J.biUnion (fun p => (foreign p).finsetCells)) : Set (Site 3)) := by
    ext u
    simp only [region, Finset.mem_coe, Finset.mem_sdiff, HalfOpenLatticeBox.mem_finsetCells_iff,
      Set.mem_diff, Finset.mem_union, Set.mem_union]
  have hConnected' : RegionPathConnected LatticeUnitAdjacent (region : Set (Site 3)) := by
    rw [hRegionSet]
    simpa only [Finset.coe_union] using hConnected
  have hRegionPath : RegionPathConnected WireGridAdjacent (region : Set (Site 3)) := by
    intro x y hx hy
    apply Relation.ReflTransGen.mono ?_ (hConnected' hx hy)
    rintro u v ⟨hu, hv, j, hs, he⟩
    exact ⟨hu, hv, j, hs.imp Eq.symm Eq.symm, he⟩
  have hGrid (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 2) :
      ((Sum.elim W E) p).lower j ∈ lateral j ∧ ((Sum.elim W E) p).upper j ∈ lateral j := by
    cases p with
    | inl p => exact hWGrid p (Finset.inl_mem_disjSum.mp hp) j
    | inr p => exact hEGrid p (Finset.inr_mem_disjSum.mp hp) j
  have hCombined : (fun p => tailPrismBox time height ((Sum.elim W E) p)) = Sum.elim native foreign := by
    funext p
    cases p <;> rfl
  have hPath' : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior ambient (I.disjSum J) (fun p => tailPrismBox time height ((Sum.elim W E) p)) : Set (Site 3)) := by
    rw [hCombined, hRead]
    exact hRegionPath
  have hNE' : (cohortCommonExterior ambient (I.disjSum J) (fun p => tailPrismBox time height ((Sum.elim W E) p))).Nonempty := by
    rw [hCombined, hRead]
    exact hNE
  have result := exists_fixedGapPlaneChart_of_connected mesh height hHeight time B
    (I.disjSum J) (Sum.elim W E) lateral hWall hGrid hGap hPath' hNE'
  rw [hCombined, hRead] at result
  exact result

end ContinuousRectangleTilings

end

/-! Render every literal normal block of one selected phase window.
The W/E activity masks are the same masks consumed by SingleMovePhase.
All source owners and the exact stationary atlas are constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry_p2mProof_7a37c6d2519a
    {M : ℕ+} {movie : Fin 4} {r : CollectorPhaseGroup M} {pad : ℕ}
    (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
    (source : PeriodicMovieClip M movie) (shift : Site 3) (hPhase : source.phaseGroup = r)
    (time : ℤ) (height before after minimum bound gap depth mesh gridMesh : ℕ)
    (hMinimum : 0 < minimum) (hMesh : 0 < mesh) (hMeshGrid : mesh ≤ gridMesh) (hHeight : mesh ≤ height)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound) (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j)
    (hKeep : shift source.normal = 0) (gridPhase : Site 2)
    {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) :
    let axis := r.1
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    let cuts := fun j => wallTrimmedGridCuts (plane.lower j) (plane.upper j) (gridPhase j) gridMesh
    let ambient := tailPrismBox time height plane
    let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
    let foreign := fun p => tailPrismBox time height (phaseLateralBox (E p) axis f)
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE := fun k => J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let active := fun k => source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    let projected := fun B : HalfOpenLatticeBox 3 => (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    (∀ j, (gridMesh : ℤ) ≤ plane.upper j - plane.lower j) →
    (∀ p ∈ I, ∀ j, (phaseLateralBox (W p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (W p) axis f).upper j ∈ cuts j) →
    (∀ p ∈ J, ∀ j, (phaseLateralBox (E p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (E p) axis f).upper j ∈ cuts j) →
    (∀ b j q, q ∈ cuts j → q ≤ (phaseLateralBox (sourceFoot b) axis f).lower j - (depth : ℤ) ∨
      (phaseLateralBox (sourceFoot b) axis f).upper j + (depth : ℤ) ≤ q) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b p, p ∈ I → Disjoint (sourceFoot b).finsetCells (W p).finsetCells) →
    (∀ b p, p ∈ J → Disjoint (sourceFoot b).finsetCells (E p).finsetCells) →
    (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
    (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient ∧ (∀ j, (foreign p).lower j < (foreign p).upper j) ∧
      ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
    ∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e ((projectedLatticeBox (extrudedBox movie time height A) target).finsetCells \
        (((activeW k).biUnion fun p => projected (W p)) ∪ (activeE k).biUnion (fun p => projected (E p)))))
      input output (active k)) := by
  intro axis target e f plane cuts ambient native foreign sourceFoot z activeW activeE active L R input output projected
    hSpan hWGrid hEGrid hCutAvoid hSourceNest hSourceW hSourceE hNativePath hNativeNE hForeign hPair hClear k hk
  have hAxis : source.normal = axis := congrArg Prod.fst hPhase
  have hMovie : target.succAbove (e 0) = movie := phaseMovieFirstEquiv_spec movie axis
  have hTerminal := source.singleMove_movieFirstEndpoints shift A time height before after minimum bound gap depth
    hTime hBefore hAfter hWidth hMargin hMoved
  dsimp only at hTerminal
  simp only [PeriodicMovieClip.axis, hAxis] at hTerminal
  obtain ⟨hTerminalSep, hTerminalData⟩ := hTerminal
  have active_bounds (p : ι) (hp : p ∈ activeW k) :
      (W p).lower axis ≤ z k ∧ z k < (W p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    exact ⟨h.1, by omega⟩
  have hEW (p : ρ) (hp : p ∈ activeE k) : (E p).lower axis ≤ z k ∧ z k < (E p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    exact ⟨h.1, by omega⟩
  have hEsep : ((activeE k : Finset ρ) : Set ρ).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) 1 := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne).phaseLateral_of_common_axis
      (by omega) (z k) (hEW p hp) (hEW q hq) f
    exact ⟨j.succ, hj⟩
  have hEclear (p : ρ) (hp : p ∈ activeE k) (q : ι) (hq : q ∈ activeW k) :
      (foreign p).SeparatedBy (native q) 1 := by
    obtain ⟨j, hj⟩ := (hClear p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1).phaseLateral_of_common_axis
      (by omega) (z k) (hEW p hp) (active_bounds q hq) f
    exact ⟨j.succ, hj⟩
  obtain ⟨chart, hGrid, _⟩ := exists_mixedNativePlaneGridChart mesh height hHeight time plane
    (activeW k) (fun p => phaseLateralBox (W p) axis f) (activeE k) (fun p => phaseLateralBox (E p) axis f) cuts
    (hNativePath k hk) (hNativeNE k hk)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).2.1)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).2.2) hEsep hEclear
    (fun j => wallTrimmedGridCuts_walls _ _ _ _)
    (fun p hp => hWGrid p (Finset.mem_filter.mp hp).1)
    (fun p hp => hEGrid p (Finset.mem_filter.mp hp).1)
    (fun j x y hx hy hxy => (Int.ofNat_le.mpr hMeshGrid).trans (wallTrimmedGridCuts_gap _ _ _ _ (hSpan j) x y hx hy hxy))
  have hTail (b : Bool) : tailLatticeBox (if b then output else input) = phaseLateralBox (sourceFoot b) axis f := by
    cases b
    · exact phaseLateralBox_eq_stationary_tail movie axis e hMovie time before source.footprint
    · exact phaseLateralBox_eq_stationary_tail movie axis e hMovie _ after (source.footprint.translate shift)
  have hSeed (b : Bool) (ha : active k) : Fin.cons time (tailLatticeBox (if b then output else input)).lower ∈
      ambient.finsetCells \ (((activeW k).biUnion fun p => (native p).finsetCells) ∪ (activeE k).biUnion (fun p => (foreign p).finsetCells)) := by
    rw [hTail]
    have hSourceActive : (sourceFoot b).lower axis ≤ z k ∧ z k < (sourceFoot b).upper axis := by
      have hn := source.normalLength_cast
      have hs : source.normalStart = source.footprint.lower axis := by simp only [PeriodicMovieClip.normalStart, hAxis]
      rw [hAxis, hs] at hn
      change source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ) at ha
      cases b
      · change source.footprint.lower axis ≤ z k ∧ z k < source.footprint.upper axis
        omega
      · have ht : shift axis = 0 := hAxis ▸ hKeep
        change shift axis + source.footprint.lower axis ≤ z k ∧ z k < shift axis + source.footprint.upper axis
        rw [ht]
        omega
    have hPos (j : Fin 3) (hj : j ≠ axis) : (sourceFoot b).lower j < (sourceFoot b).upper j := by
      have hj' : j ≠ source.normal := by simpa only [hAxis] using hj
      have hw := (hWidth j hj').1
      have hm := Int.natCast_pos.mpr hMinimum
      cases b
      · change source.footprint.lower j < source.footprint.upper j
        omega
      · change shift j + source.footprint.lower j < shift j + source.footprint.upper j
        omega
    have hs := actualSingleMove_endpoint_seed A (sourceFoot b) ((activeW k).disjSum (activeE k)) (Sum.elim W E)
      axis f (z k) time height (hMesh.trans_le hHeight) (hSourceNest b) hSourceActive hPos
      (by rintro (p | p) hp
          · exact active_bounds p (Finset.inl_mem_disjSum.mp hp)
          · exact hEW p (Finset.inr_mem_disjSum.mp hp))
      (by rintro (p | p) hp
          · exact hSourceW b p (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
          · exact hSourceE b p (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1)
    have hCombined : (fun p => tailPrismBox time height (phaseLateralBox ((Sum.elim W E) p) axis f)) = Sum.elim native foreign := by
      funext p; cases p <;> rfl
    rw [hCombined, cohortCommonExterior_disjSum] at hs
    exact hs
  have hGeometry := singleMoveBlockGeometry_of_planeChart (bound := bound) (gap := gap) (depth := depth)
    hMinimum chart cuts hGrid input output (active k)
    hTerminalSep (fun b ha => by
      obtain ⟨hn, hw, hc, _⟩ := hTerminalData b
      refine ⟨hn, hw, hc, hSeed b ha, ?_⟩
      change ∀ j : Fin 2, ∀ q, q ∈ cuts j →
        q ≤ (tailLatticeBox (if b then output else input)).lower j - (depth : ℤ) ∨
          (tailLatticeBox (if b then output else input)).upper j + (depth : ℤ) ≤ q
      rw [hTail b]
      exact hCutAvoid b)
  have hMask := actualSingleMove_stationaryMask_movieFirst movie axis e hMovie time height A (activeW k) W (activeE k) E
  dsimp only at hMask
  have hCombined : (fun p => tailPrismBox time height
      ((Sum.elim (fun p => phaseLateralBox (W p) axis f) (fun p => phaseLateralBox (E p) axis f)) p)) =
      Sum.elim native foreign := by
    funext p
    cases p <;> rfl
  rw [hCombined, cohortCommonExterior_disjSum] at hMask
  rw [hMask]
  exact hGeometry

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry_p2mProof_7a37c6d2519a := @ContinuousRectangleTilings.SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry_p2mProof_7a37c6d2519a
