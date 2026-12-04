-- Prove2me | solution 1 for ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster.exists_positiveCapCatalogue_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:09:55.787675+00:00
-- url     : https://prove2.me/submissions/4807400e-ebcd-4afc-9d3c-f46903fa2615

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_78.hex_82.Def_RectangleTilingsSpacedCapCollarCatalogue
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_34.hex_10.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_rosteredCapCoreWithCollars

/-! Join the actual outer cap core to its separate physical collars. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A disjoint family of enclosure complements and the interior collar
shells together leave exactly the original physical columns. -/
theorem collar_cores_cover_puncture {ι : Type*} (I : Finset ι) (base : Finset (Site 3))
    (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer) :
    let core := base \ I.biUnion outer
    let shell (p : ι) := outer p \ inner p
    Disjoint core (I.biUnion shell) ∧
    (I : Set ι).PairwiseDisjoint shell ∧
    core ∪ I.biUnion shell = base \ I.biUnion inner := by
  intro core shell
  refine ⟨?_, fun p hp q hq hn => (hSep hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hv).1⟩)
  · ext u
    simp only [core, shell, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hb, hO⟩ | ⟨p, hp, hu, hi⟩)
      · exact ⟨hb, fun ⟨p, hp, h⟩ => hO ⟨p, hp, hInside p hp h⟩⟩
      · refine ⟨hBase p hp hu, ?_⟩
        rintro ⟨q, hq, hv⟩
        by_cases h : p = q
        · subst q; exact hi hv
        · exact Finset.disjoint_left.mp (hSep hp hq h) hu (hInside q hq hv)
    · rintro ⟨hb, hI⟩
      by_cases hO : ∃ p ∈ I, u ∈ outer p
      · obtain ⟨p, hp, hu⟩ := hO
        exact Or.inr ⟨p, hp, hu, fun h => hI ⟨p, hp, h⟩⟩
      · exact Or.inl ⟨hb, hO⟩





end ContinuousRectangleTilings

end

/-! Read exact boundary margins from the full actual fat partition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings



theorem projectedLatticeBox_cells_subset_of_extruded {D : HalfOpenLatticeBox 4}
    (movie : Fin 4) (start : ℤ) (height : ℕ) (U : Finset (Site 3))
    (hD : D.lower movie < D.upper movie)
    (hSub : D.finsetCells ⊆ extrudedRegion movie start height U) :
    (projectedLatticeBox D movie).finsetCells ⊆ U := by
  intro v hv
  let u : Site 4 := Fin.insertNth movie (D.lower movie) v
  have hu : u ∈ D.finsetCells := by
    apply (D.mem_finsetCells_iff _).mpr
    intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simpa only [u, Fin.insertNth_apply_same] using And.intro (le_refl (D.lower movie)) hD
    · simpa only [u, Fin.insertNth_apply_succAbove] using
        ((projectedLatticeBox D movie).mem_finsetCells_iff v).mp hv k
  simpa only [u, Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hSub hu)).2.2



end ContinuousRectangleTilings

end

/-! Phase-preserving asymmetric collars with a common spaced roster of
outer endpoints. Every inner body remains literal. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings






namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

theorem separatedFromInner {p : ι} (hp : p ∈ I) {Q : HalfOpenLatticeBox 3}
    (hQ : Q.IsNestedIn B) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hOutside : Q.SeparatedBy (R.outer p) 0) :
    Q.SeparatedBy (X p) (margin : ℤ) := by
  obtain ⟨j, hLeft | hRight⟩ := hOutside
  · have hPad := R.lower_pad p hp j
    have hN := (hQ j).1
    have hP := hPos j
    refine ⟨j, Or.inl ?_⟩
    rcases hPad with ⟨hWall, _⟩ | ⟨hGap, _⟩ <;> omega
  · have hPad := R.upper_pad p hp j
    have hN := (hQ j).2.2
    have hP := hPos j
    refine ⟨j, Or.inr ?_⟩
    rcases hPad with ⟨hWall, _⟩ | ⟨hGap, _⟩ <;> omega



end SpacedPeriodicEnclosureRoster

end ContinuousRectangleTilings

end

/-! Combine the exact wide core and actual positive collar catalogue in
one cap tiling while retaining each source's geometry and ownership. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StationaryColumnCollar
open scoped Classical

namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

private theorem separation_zero_of_disjoint {d : ℕ} {D E : HalfOpenLatticeBox d}
    (hD : ∀ j, D.lower j < D.upper j) (hE : ∀ j, E.lower j < E.upper j)
    (h : Disjoint D.finsetCells E.finsetCells) : D.SeparatedBy E 0 := by
  classical
  by_contra hh
  have hMeet (j : Fin d) : D.lower j < E.upper j ∧ E.lower j < D.upper j := by
    constructor
    · by_contra! he
      exact hh ⟨j, Or.inr (by omega)⟩
    · by_contra! he
      exact hh ⟨j, Or.inl (by omega)⟩
  let x (j : Fin d) := max (D.lower j) (E.lower j)
  have hXD : x ∈ D.finsetCells := (D.mem_finsetCells_iff x).mpr (fun j =>
    ⟨le_max_left _ _, max_lt_iff.mpr ⟨hD j, (hMeet j).2⟩⟩)
  have hXE : x ∈ E.finsetCells := (E.mem_finsetCells_iff x).mpr (fun j =>
    ⟨le_max_right _ _, max_lt_iff.mpr ⟨(hMeet j).1, hE j⟩⟩)
  exact Finset.disjoint_left.mp h hXD hXE
private theorem outerWalls (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    {wall : ℕ} (hWall : wall ≤ spacing) (p : ι) (hp : p ∈ I) (j : Fin 3) :
    (R.outer p).NormalWallMargins B j wall := by
  have hN := (R.enclosed p hp).2 j
  obtain ⟨hl, hu⟩ := R.endpoints p hp j
  constructor
  · by_cases he : (R.outer p).lower j = B.lower j
    · exact Or.inl he
    · exact Or.inr ((Int.ofNat_le.mpr hWall).trans
        (R.spaced j _ (R.keep_fixed j (hFaces j).1) _ hl (lt_of_le_of_ne hN.1 (Ne.symm he))))
  · by_cases he : (R.outer p).upper j = B.upper j
    · exact Or.inl he
    · exact Or.inr ((Int.ofNat_le.mpr hWall).trans
        (R.spaced j _ hu _ (R.keep_fixed j (hFaces j).2) (lt_of_le_of_ne hN.2.2 he)))

private theorem collarNormalGeometry {emitting : ι → Bool} (f : R.CollarKey emitting)
    {movie : Fin 4} {Q : HalfOpenLatticeBox 4} {wall far : ℕ}
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hWall : wall ≤ spacing) (hMin : wall ≤ margin)
    (hInner : (wall : ℤ) ≤ (X f.1.val).upper f.2.val.1 - (X f.1.val).lower f.2.val.1)
    (hRoom : ((margin + endpointAvoidanceWidth budget M spacing : ℕ) : ℤ) + 2 * (far : ℤ) ≤
      B.upper f.2.val.1 - B.lower f.2.val.1)
    (hShape : let j := f.2.val.1
      let a := annularGridInterval (R.outer f.1.val) (X f.1.val) j (some f.2.val.2)
      Q.lower (movie.succAbove j) = a.1 ∧ Q.upper (movie.succAbove j) = a.2 ∧
      (margin : ℤ) ≤ Q.upper (movie.succAbove j) - Q.lower (movie.succAbove j)) :
    let j := f.2.val.1
    let F := projectedLatticeBox Q movie
    F.NormalWallMargins B j wall ∧ (wall : ℤ) ≤ F.upper j - F.lower j ∧
      ((far : ℤ) ≤ F.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - F.upper j) := by
  intro j F
  let p := f.1.val
  have hp : p ∈ I := (Finset.mem_filter.mp f.1.property).1
  have hBoth := R.outerWalls hFaces hWall p hp j
  have hWidth : (wall : ℤ) ≤ F.upper j - F.lower j := (Int.ofNat_le.mpr hMin).trans hShape.2.2
  have hGrow := R.growth p hp j
  obtain ⟨hLo, hHi, _⟩ := hShape
  have hOuterInner := (R.enclosed p hp).1 j
  have hIn := (R.enclosed p hp).2 j
  change F.lower j = _ at hLo
  change F.upper j = _ at hHi
  change (wall : ℤ) ≤ (X p).upper j - (X p).lower j at hInner
  change ((margin + endpointAvoidanceWidth budget M spacing : ℕ) : ℤ) + 2 * (far : ℤ) ≤
    B.upper j - B.lower j at hRoom
  dsimp only [j, p] at *
  cases hs : f.2.val.2 <;> simp only [hs, annularGridInterval] at hLo hHi
  · refine ⟨⟨?_, Or.inr (by omega)⟩, hWidth, ?_⟩
    · rw [hLo]
      exact hBoth.1
    · rw [hLo, hHi]
      by_contra! hf
      omega
  · refine ⟨⟨Or.inr (by omega), ?_⟩, hWidth, ?_⟩
    · rw [hHi]
      exact hBoth.2
    · rw [hLo, hHi]
      by_contra! hf
      omega



theorem exists_positiveCapCatalogue_four_p2mProof_ef1b682f2566 {P : Finset (Box 4)}
    {C : ℕ} (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C)
    (movie : Fin 4) (start : ℤ) (height wall far guard transverseGuard space portBudget coreWidth splitLimit : ℕ)
    (H : AuxiliaryBasePrimitiveCover M coreWidth splitLimit (cohortCommonExterior B I R.outer))
    (hNonempty : 0 < H.count)
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C guard + 2 * C + (M : ℕ)) +
        endpointAvoidanceWidth portBudget M (guard + C + (M : ℕ)) : ℕ) : ℤ) ≤
          (H.box p).upper j - (H.box p).lower j)
    (hCoreWidth : 0 < coreWidth) (hWallPos : 0 < wall)
    (hCoreNormal : ∀ p, let j := H.normal p
      (H.box p).NormalWallMargins B j wall ∧ (wall : ℤ) ≤ (H.box p).upper j - (H.box p).lower j ∧
      ((far : ℤ) ≤ (H.box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (H.box p).upper j))
    (hTime : 2 * C + (M : ℕ) ≤ height)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hWallSpacing : wall ≤ spacing) (hWallMargin : wall ≤ margin)
    (hSpaceMargin : space ≤ margin) (hTransverseGuard : transverseGuard ≤ guard)
    (hRoomFar : ∀ j, ((margin + endpointAvoidanceWidth budget M spacing : ℕ) : ℤ) + 2 * (far : ℤ) ≤ B.upper j - B.lower j)
    (hOuterPair : (I : Set ι).PairwiseDisjoint fun p => (R.outer p).finsetCells)
    (emitting : ι → Bool) (D : R.CollarKey emitting → HalfOpenLatticeBox 4)
    (hCount : Fintype.card (R.CollarKey emitting) + splitLimit ≤ portBudget)
    (hInner : ∀ p ∈ I, emitting p = true → ∀ j, (wall : ℤ) ≤ (X p).upper j - (X p).lower j)
    (hInnerPos : ∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j)
    (hCollarShape : ∀ f, let n := f.2.val.1
      let i := movie.succAbove n
      let a := annularGridInterval (R.outer f.1.val) (X f.1.val) n (some f.2.val.2)
      (D f).lower i = a.1 ∧ (D f).upper i = a.2 ∧ (margin : ℤ) ≤ (D f).upper i - (D f).lower i ∧
      (M : ℤ) ∣ (D f).upper i - (D f).lower i ∧ (D f).upper movie = start + (height : ℤ) ∧
      (∀ j ≠ i, (C : ℤ) ≤ (D f).upper j - (D f).lower j ∧ (D f).upper j - (D f).lower j < (C : ℤ) + (M : ℤ)))
    (hCollarEarly : ∀ f j, j ≠ f.2.val.1 →
      (R.outer f.1.val).lower j + (transverseGuard : ℤ) ≤ (D f).lower (movie.succAbove j) ∧
      (D f).upper (movie.succAbove j) + (transverseGuard : ℤ) ≤ (R.outer f.1.val).upper j)
    (hCollarHelp : ∀ f, let j := nextAxis f.2.val.1
      (R.outer f.1.val).lower j + (guard : ℤ) ≤ (D f).lower (movie.succAbove j) ∧
      (D f).upper (movie.succAbove j) + (guard : ℤ) ≤ (R.outer f.1.val).upper j)
    (hCollarNest : ∀ f, (projectedLatticeBox (D f) movie).IsNestedIn (R.outer f.1.val))
    (hCollarClear : ∀ f p, p ∈ I → (projectedLatticeBox (D f) movie).SeparatedBy (X p) (space : ℤ))
    (hCollarPair : Pairwise fun p q => (projectedLatticeBox (D p) movie).SeparatedBy (projectedLatticeBox (D q) movie) (guard : ℤ))
    (hCollarIn : Finset.univ.biUnion (fun p => (D p).finsetCells) ⊆ R.collarLayer movie start height)
    (hCollarTile : FiniteRegionTiling P (R.collarLayer movie start height \ Finset.univ.biUnion (fun p => (D p).finsetCells)))
    (reserved : Finset (Site 3)) (hReserved : reserved ⊆ I.biUnion fun p => (X p).finsetCells)
    (hNeutral : FiniteRegionTiling P (extrudedRegion movie start height ((I.biUnion fun p => (X p).finsetCells) \ reserved))) :
    ∃ E : PositiveCapCatalogue (P := P) (M := M) (I := I) (B := B) (X := X)
      movie start height C wall far guard transverseGuard space portBudget reserved,
      ∀ p r, r ∈ I → emitting r = false → (E.ports.footprint p).SeparatedBy (R.outer r) 0 := by
  let V := cohortCommonExterior B I R.outer
  let stock := I.biUnion fun p => (X p).finsetCells
  let coreLayer := extrudedRegion movie start height V
  let collarLayer := R.collarLayer movie start height
  let neutralLayer := extrudedRegion movie start height (stock \ reserved)
  let active := extrudedRegion movie start height (B.finsetCells \ stock)
  have hStock : stock ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun p hp =>
    ((R.enclosed p hp).1.finsetCells_subset).trans ((R.enclosed p hp).2.finsetCells_subset)
  have hCollarCover : (Finset.univ : Finset (↥I)).biUnion
      (fun p => (R.outer p.val).finsetCells \ (X p.val).finsetCells) =
      I.biUnion (fun p => (R.outer p).finsetCells \ (X p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, h⟩ => ⟨p.val, p.property, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
  obtain ⟨hDisj, _, hRead⟩ := collar_cores_cover_puncture I B.finsetCells
    (fun p => (R.outer p).finsetCells) (fun p => (X p).finsetCells)
    (fun p hp => (R.enclosed p hp).1.finsetCells_subset)
    (fun p hp => (R.enclosed p hp).2.finsetCells_subset) hOuterPair
  have hCollarRead : collarLayer = extrudedRegion movie start height
      (I.biUnion fun p => (R.outer p).finsetCells \ (X p).finsetCells) := by
    change R.collarLayer movie start height = _
    rw [← hCollarCover, extrudedRegion_biUnion]
  have hLayerDisj : Disjoint coreLayer collarLayer := by
    rw [hCollarRead]
    exact extrudedRegion_disjoint _ _ _ hDisj
  have hLayers : coreLayer ∪ collarLayer = active := by
    rw [hCollarRead]
    change coreLayer ∪ _ = extrudedRegion movie start height (B.finsetCells \ I.biUnion fun p => (X p).finsetCells)
    rw [← hRead]
    ext u
    simp only [coreLayer, V, cohortCommonExterior, Finset.mem_union, mem_extrudedRegion]
    tauto
  have hAll : active ∪ neutralLayer = extrudedRegion movie start height (B.finsetCells \ reserved) := by
    ext u
    have hSub (w : Site 3) (hw : w ∈ stock) : w ∈ B.finsetCells := hStock hw
    have hRes (w : Site 3) (hw : w ∈ reserved) : w ∈ stock := hReserved hw
    simp only [active, neutralLayer, Finset.mem_union, Finset.mem_sdiff, mem_extrudedRegion]
    specialize hSub (Fin.removeNth movie u)
    specialize hRes (Fin.removeNth movie u)
    tauto
  have hNeutralDisj : Disjoint active neutralLayer :=
    extrudedRegion_disjoint _ _ _ (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)
  let n (f : R.CollarKey emitting) := f.2.val.1
  have hShape (f : R.CollarKey emitting) :
      (D f).lower (movie.succAbove (n f)) < (D f).upper (movie.succAbove (n f)) :=
    sub_pos.mp ((Int.ofNat_lt.mpr (hWallPos.trans_le hWallMargin)).trans_le (hCollarShape f).2.2.1)
  obtain ⟨Q, channels, ports, _, hCoreEnds, hCoreSub, hCoreWalls, hPortsWidth, hPortsPair, ⟨key, hKey⟩,
    hSrc, hTile⟩ := H.exists_rosteredCapCoreWithCollars emit hC movie start height guard portBudget
      collarLayer D n hTime hCount hWide (fun f => (hCollarShape f).2.2.2.1) hShape
      (fun f => (hCollarShape f).2.2.2.2.2) (fun f => (hCollarShape f).2.2.2.2.1)
      hCollarPair hCollarIn hCollarTile hLayerDisj
  rw [hLayers] at hSrc hTile
  let keySpace := Fin H.count ⊕ R.CollarKey emitting
  let raw : keySpace → HalfOpenLatticeBox 4 := Sum.elim Q D
  let axis : keySpace → Fin 3 := Sum.elim H.normal n
  let helper (p : keySpace) := nextAxis (axis p)
  have hCoreP (p : Fin H.count) (j : Fin 3) : (H.box p).lower j < (H.box p).upper j := by
    by_cases hj : j = H.normal p
    · exact hj ▸ (H.geometry p).supportPositive
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hCoreWidth).trans_le ((H.geometry p).transverseFat j hj))
  have hCoreBox (p : Fin H.count) : (H.box p).IsNestedIn B := by
    have hh := Finset.subset_biUnion_of_mem (fun q => (H.box q).finsetCells) (Finset.mem_univ p)
    exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hCoreP p)
      (hh.trans ((le_of_eq H.cover).trans Finset.sdiff_subset))
  have hLiteralFootprints (p : Fin ports.count) :
      ports.footprint p = projectedLatticeBox (raw (key p)) movie :=
    congrArg (fun box => projectedLatticeBox box movie) (hKey p).1
  have hRawTrans (p : keySpace) (j : Fin 3) (hj : j ≠ axis p) :
      B.lower j + (transverseGuard : ℤ) ≤ (raw p).lower (movie.succAbove j) ∧
      (raw p).upper (movie.succAbove j) + (transverseGuard : ℤ) ≤ B.upper j := by
    cases p with
    | inl p =>
      have hw := hCoreWalls p j hj
      have hn := hCoreBox p j
      have hg := Int.ofNat_le.mpr hTransverseGuard
      change B.lower j + (transverseGuard : ℤ) ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + (transverseGuard : ℤ) ≤ B.upper j
      exact ⟨by omega, by omega⟩
    | inr f =>
      have hw := hCollarEarly f j hj
      have hn := (R.enclosed f.1.val (Finset.mem_filter.mp f.1.property).1).2 j
      change B.lower j + (transverseGuard : ℤ) ≤ (D f).lower (movie.succAbove j) ∧
        (D f).upper (movie.succAbove j) + (transverseGuard : ℤ) ≤ B.upper j
      exact ⟨by omega, by omega⟩
  have hRawHelper (p : keySpace) :
      B.lower (helper p) + (guard : ℤ) ≤ (raw p).lower (movie.succAbove (helper p)) ∧
      (raw p).upper (movie.succAbove (helper p)) + (guard : ℤ) ≤ B.upper (helper p) := by
    cases p with
    | inl p =>
      have hw := hCoreWalls p (nextAxis (H.normal p)) (nextAxis_ne _)
      have hn := hCoreBox p (nextAxis (H.normal p))
      change B.lower (nextAxis (H.normal p)) + (guard : ℤ) ≤ (Q p).lower (movie.succAbove (nextAxis (H.normal p))) ∧
        (Q p).upper (movie.succAbove (nextAxis (H.normal p))) + (guard : ℤ) ≤ B.upper (nextAxis (H.normal p))
      exact ⟨by omega, by omega⟩
    | inr f =>
      have hw := hCollarHelp f
      have hn := (R.enclosed f.1.val (Finset.mem_filter.mp f.1.property).1).2 (nextAxis f.2.val.1)
      change B.lower (nextAxis f.2.val.1) + (guard : ℤ) ≤ (D f).lower (movie.succAbove (nextAxis f.2.val.1)) ∧
        (D f).upper (movie.succAbove (nextAxis f.2.val.1)) + (guard : ℤ) ≤ B.upper (nextAxis f.2.val.1)
      exact ⟨by omega, by omega⟩
  have hRawNormal (p : keySpace) :
      let j := axis p
      let F := projectedLatticeBox (raw p) movie
      F.NormalWallMargins B j wall ∧ (wall : ℤ) ≤ F.upper j - F.lower j ∧
      ((far : ℤ) ≤ F.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - F.upper j) := by
    cases p with
    | inl p =>
      obtain ⟨hl, hu⟩ := hCoreEnds p
      let j := H.normal p
      let lower := (Q p).lower (movie.succAbove j)
      let upper := (Q p).upper (movie.succAbove j)
      change ((lower = B.lower j ∨ (wall : ℤ) ≤ lower - B.lower j) ∧
        (upper = B.upper j ∨ (wall : ℤ) ≤ B.upper j - upper)) ∧
        (wall : ℤ) ≤ upper - lower ∧ ((far : ℤ) ≤ lower - B.lower j ∨ (far : ℤ) ≤ B.upper j - upper)
      change lower = (H.box p).lower j at hl
      change upper = (H.box p).upper j at hu
      rw [hl, hu]
      exact hCoreNormal p
    | inr f =>
      exact R.collarNormalGeometry f hFaces hWallSpacing hWallMargin
        (hInner _ (Finset.mem_filter.mp f.1.property).1 (Finset.mem_filter.mp f.1.property).2 _) (hRoomFar _)
        ⟨(hCollarShape f).1, (hCollarShape f).2.1, (hCollarShape f).2.2.1⟩
  have hOuterPos (r : ι) (hr : r ∈ I) (j : Fin 3) : (R.outer r).lower j < (R.outer r).upper j := by
    have hn := (R.enclosed r hr).1 j
    exact hn.1.trans_lt ((hInnerPos r hr j).trans_le hn.2.2)
  have hCoreOuter (p : Fin H.count) (r : ι) (hr : r ∈ I) :
      let g := projectedLatticeBox (Q p) movie
      (∀ j, g.lower j < g.upper j) ∧ g.IsNestedIn B ∧ g.SeparatedBy (R.outer r) 0 := by
      let Qp := projectedLatticeBox (Q p) movie
      have hNear := hRawNormal (Sum.inl p)
      have hReadBox : ports.box (key.symm (.inl p)) = Q p := by
        rw [(hKey _).1, Equiv.apply_symm_apply]
        rfl
      have hT : (Q p).lower movie < (Q p).upper movie := by
        have h := hPortsWidth (key.symm (.inl p)) movie (by
          rw [(hKey _).2, Equiv.apply_symm_apply]; exact Ne.symm (Fin.succAbove_ne _ _))
        rw [hReadBox] at h
        exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le h)
      have hSub := projectedLatticeBox_cells_subset_of_extruded movie start height _ hT (hCoreSub p)
      have hQp (j : Fin 3) : Qp.lower j < Qp.upper j := by
        by_cases hj : j = H.normal p
        · subst j
          exact sub_pos.mp ((Int.ofNat_lt.mpr hWallPos).trans_le hNear.2.1)
        · have he := hPortsWidth (key.symm (.inl p)) (movie.succAbove j) (by
            rw [(hKey _).2, Equiv.apply_symm_apply]
            exact fun h => hj (Fin.succAbove_right_injective h))

          rw [hReadBox] at he
          exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le he)
      have hOuter : Disjoint Qp.finsetCells (R.outer r).finsetCells := by
        have hh := Finset.subset_biUnion_of_mem (fun q => (H.box q).finsetCells) (Finset.mem_univ p)
        have hCoreOutside : Disjoint V (I.biUnion fun q => (R.outer q).finsetCells) := Finset.sdiff_disjoint
        have hOuterCell : (R.outer r).finsetCells ⊆ I.biUnion (fun q => (R.outer q).finsetCells) :=
          Finset.subset_biUnion_of_mem (fun q => (R.outer q).finsetCells) hr
        exact hCoreOutside.mono (hSub.trans (hh.trans (le_of_eq H.cover))) hOuterCell
      exact ⟨hQp,
        HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hQp (hSub.trans (hCoreBox p).finsetCells_subset),
        separation_zero_of_disjoint hQp (hOuterPos r hr) hOuter⟩
  have hRawClear (p : keySpace) (r : ι) (hr : r ∈ I) :
      (projectedLatticeBox (raw p) movie).SeparatedBy (X r) (space : ℤ) := by
    cases p with
    | inl p =>
      obtain ⟨hPos, hNest, hOut⟩ := hCoreOuter p r hr
      exact (R.separatedFromInner hr hNest hPos hOut).lower_gap (Int.ofNat_le.mpr hSpaceMargin)
    | inr f => exact hCollarClear f r hr
  have hRawNeutral (p : keySpace) (r : ι) (hr : r ∈ I) (hNeutral : emitting r = false) :
      (projectedLatticeBox (raw p) movie).SeparatedBy (R.outer r) 0 := by
    cases p with
    | inl p => exact (hCoreOuter p r hr).2.2
    | inr f =>
      obtain ⟨hOwner, hEmitting⟩ := Finset.mem_filter.mp f.1.property
      have hNe : f.1.val ≠ r := fun he => Bool.noConfusion (hEmitting.symm.trans ((congrArg emitting he).trans hNeutral))
      have hPos (j : Fin 3) : (projectedLatticeBox (D f) movie).lower j < (projectedLatticeBox (D f) movie).upper j := by
        by_cases h : j = f.2.val.1
        · subst j
          exact hShape f
        · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le
            ((hCollarShape f).2.2.2.2.2 _ (fun he => h (Fin.succAbove_right_injective he))).1)
      exact separation_zero_of_disjoint hPos (hOuterPos r hr)
        ((hOuterPair hOwner hr hNe).mono_left (hCollarNest f).finsetCells_subset)
  refine ⟨{
    channels := channels
    ports := ports
    positive := Nat.zero_lt_of_lt (key.symm (.inl ⟨0, hNonempty⟩)).isLt
    widths := hPortsWidth
    pair := hPortsPair
    transverse := ?_
    helper := helper ∘ key
    helper_clear := ?_
    normal := ?_
    clear_stock := ?_
    inside := ?_
    tile := ?_ }, ?_⟩
  · intro p j hj
    rw [hLiteralFootprints]
    exact hRawTrans (key p) j (fun h => hj ((congrArg movie.succAbove h).trans (hKey p).2.symm))
  · intro p
    rw [hLiteralFootprints]
    exact hRawHelper (key p)
  · intro p j hj
    have he : j = axis (key p) := Fin.succAbove_right_injective (hj.trans (hKey p).2)
    subst j
    rw [hLiteralFootprints]
    exact hRawNormal (key p)
  · intro p q hq
    rw [hLiteralFootprints]
    exact hRawClear (key p) q hq
  · rw [← hAll]
    exact hSrc.trans Finset.subset_union_left
  · rw [← hAll]
    have hs : (active ∪ neutralLayer) \ channels = (active \ channels) ∪ neutralLayer := by
      ext u
      have hNo : u ∈ neutralLayer → u ∉ channels :=
        fun hn hc => Finset.disjoint_left.mp hNeutralDisj (hSrc hc) hn
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hs]
    exact hTile.union hNeutral (hNeutralDisj.mono_left Finset.sdiff_subset)
  · intro p r hr hNeutral
    change (ports.footprint p).SeparatedBy (R.outer r) 0
    rw [hLiteralFootprints]
    exact hRawNeutral (key p) r hr hNeutral

end SpacedPeriodicEnclosureRoster
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster.exists_positiveCapCatalogue_four_p2mProof_ef1b682f2566 := @ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster.exists_positiveCapCatalogue_four_p2mProof_ef1b682f2566
