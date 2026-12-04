-- Prove2me | Definitions.hex_14.hex_1b.Def_RectangleTilingsFlexibleLateCapCollar
-- name    : RectangleTilingsFlexibleLateCapCollar
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:16.69299+00:00
-- url     : https://prove2.me/theorems/141b7ca5-57ee-554c-a545-b0ae0f48c4e9
-- title:
--   RectangleTilingsFlexibleLateCapCollar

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
import Definitions.hex_50.hex_d0.Def_RectangleTilingsFlexibleCapCollarPrimitives
import Definitions.hex_b0.hex_17.Def_RectangleTilingsLateHelperCapFaceExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_27.hex_53.Def_RectangleTilingsCapFaceSourceSeparation
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Tile the complete variable-width physical collar with its late-separated
literal outlets removed. The same early aperture serves the cap core. -/

set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 14500
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

open ProjectedArray
open scoped Classical

theorem exists_flexibleLateCapCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {C : ℕ} (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (early late : ℕ)
      (movie : Fin 4) (start : ℤ) (height : ℕ) (W : ℤ),
    let faces := availableFaces outer inner
    let shell := outer.finsetCells \ inner.finsetCells
    let shortGap := max early C
    let wideGap := max late shortGap
    inner.IsNestedIn outer → max cutoff (2 * C + (M : ℕ)) ≤ height →
    (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
    (∀ j, 2 * (shortGap : ℤ) + 2 * (C : ℤ) + 2 * (M : ℤ) ≤ inner.upper j - inner.lower j) →
    (∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1) →
    (∀ j, ∃ b : Bool, (j, b) ∈ faces) →
    max (cutoff : ℤ) (3 * (wideGap : ℤ) + 4 * (C : ℤ) + 4 * (M : ℤ)) ≤ W →
    ∃ Q : ↥faces → HalfOpenLatticeBox 4,
      let emitted := Finset.univ.biUnion fun f => (Q f).finsetCells
      (∀ f, let n := f.val.1
        let i := movie.succAbove n
        let a := annularGridInterval outer inner n (some f.val.2)
        (Q f).lower i = a.1 ∧ (Q f).upper i = a.2 ∧ W ≤ (Q f).upper i - (Q f).lower i ∧
        (M : ℤ) ∣ (Q f).upper i - (Q f).lower i ∧ (Q f).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q f).upper j - (Q f).lower j ∧ (Q f).upper j - (Q f).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ f j, j ≠ f.val.1 → outer.lower j + (early : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (early : ℤ) ≤ outer.upper j) ∧
      (∀ f, let j := nextAxis f.val.1
        outer.lower j + (late : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (late : ℤ) ≤ outer.upper j) ∧
      (∀ f, (projectedLatticeBox (Q f) movie).SeparatedBy inner (late : ℤ)) ∧
      Pairwise (fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy (projectedLatticeBox (Q q) movie) (late : ℤ)) ∧
      faces.card ≤ 6 ∧ finiteRegionCharge (periodPalette M) shell = 0 ∧
      emitted ⊆ extrudedRegion movie start height shell ∧
      FiniteRegionTiling P (extrudedRegion movie start height shell \ emitted) := by
  obtain ⟨cutoff, build⟩ := exists_rawFlexibleCapCollar_four hP M hM 0 le_rfl
  refine ⟨cutoff, ?_⟩
  intro outer inner early late movie start height W faces shell shortGap wideGap hNest hHeight hInner hThin hGap hAvailable hW
  have hInner' (j : Fin 3) : 2 * (0 : ℤ) + (M : ℤ) < inner.upper j - inner.lower j := by
    have h := hThin j
    have hm : (0 : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr M.pos
    have he := Int.natCast_nonneg shortGap
    have hc := Int.natCast_nonneg C
    omega
  have hWide : (0 : ℤ) + 2 * (0 : ℤ) + (M : ℤ) < W := by
    have h := (le_max_right (cutoff : ℤ) _).trans hW
    have hm : (0 : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr M.pos
    have he := Int.natCast_nonneg wideGap
    have hc := Int.natCast_nonneg C
    omega
  obtain ⟨selected, _, direct, hSelected, hCount, _, hDis, hDirect, hCover, hTile, hCharge⟩ :=
    build outer inner W 0 movie start height hNest hInner hInner' hGap hAvailable le_rfl hWide
      ((le_max_left _ _).trans hW) ((le_max_left _ _).trans hHeight)
  obtain ⟨Q, hQ, hWalls, hLate, hClear, hPair⟩ :=
    lateHelperCapFaceExports_four M hC emit early late outer inner selected movie start height W hNest
      ((le_max_right _ _).trans hHeight) hThin hGap hSelected ((le_max_right _ _).trans hW)
  let patch (p : ↥faces) := facePatch outer inner selected p.val
  let slab (p : ↥faces) := extrudedRegion movie start height (patch p).finsetCells
  let rem (p : ↥faces) := slab p \ (Q p).finsetCells
  let done := extrudedRegion movie start height direct
  let emitted := Finset.univ.biUnion fun p => (Q p).finsetCells
  have hIn (p : ↥faces) : (Q p).finsetCells ⊆ slab p := (hQ p).2.2.2.2.1
  have hPatchDis : Pairwise fun p q : ↥faces => Disjoint (slab p) (slab q) :=
    fun p q hne => extrudedRegion_disjoint _ _ _ (hDis hne)
  have hDirect' (p : ↥faces) : Disjoint (slab p) done := by
    apply extrudedRegion_disjoint _ _ _
    exact hDirect.mono_left (Finset.subset_biUnion_of_mem
      (fun f : ↥faces => (patch f).finsetCells) (Finset.mem_univ p))
  have hShell : (Finset.univ.biUnion slab) ∪ done = extrudedRegion movie start height shell := by
    change (Finset.univ.biUnion (fun p => extrudedRegion movie start height (patch p).finsetCells)) ∪
      extrudedRegion movie start height direct = extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)
    rw [← extrudedRegion_biUnion, ← hCover]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  have hSub : emitted ⊆ extrudedRegion movie start height shell := by
    rw [← hShell]
    exact Finset.biUnion_subset.mpr fun p hp =>
      (hIn p).trans ((Finset.subset_biUnion_of_mem slab hp).trans Finset.subset_union_left)
  have hRem : (Finset.univ.biUnion rem) ∪ done = extrudedRegion movie start height shell \ emitted := by
    rw [← hShell]
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, rem, emitted]
    constructor
    · rintro (⟨p, hu, hNot⟩ | hu)
      · refine ⟨Or.inl ⟨p, hu⟩, ?_⟩
        rintro ⟨q, hq⟩
        by_cases he : p = q
        · exact hNot (he.symm ▸ hq)
        · exact Finset.disjoint_left.mp (hPatchDis he) hu (hIn q hq)
      · refine ⟨Or.inr hu, ?_⟩
        rintro ⟨p, hp⟩
        exact Finset.disjoint_left.mp (hDirect' p) (hIn p hp) hu
    · rintro ⟨⟨p, hp⟩ | hp, hOut⟩
      · exact Or.inl ⟨p, hp, fun h => hOut ⟨p, h⟩⟩
      · exact Or.inr hp
  refine ⟨Q, ?_, ?_, hLate, hClear, hPair, hCount, hCharge, hSub, ?_⟩
  · intro p
    obtain ⟨hl, hu⟩ := facePatch_support outer inner selected p.val
    have hWidth := (hGap p.val.1 p.val.2).resolve_left
      (by have h := (Finset.mem_filter.mp p.property).2; omega)
    have hL := (hQ p).1.trans hl
    have hU := (hQ p).2.1.trans hu
    exact ⟨hL, hU, by rw [hL, hU]; exact hWidth.1, by rw [hL, hU]; exact hWidth.2,
      (hQ p).2.2.1, (hQ p).2.2.2.1⟩
  · intro p j hj
    have hn : outer.lower j ≤ (patch p).lower j ∧ (patch p).upper j ≤ outer.upper j := by
      by_cases he : j = nextAxis p.val.1
      · subst j
        simp only [patch, facePatch, HalfOpenLatticeBox.axisSlab, Function.update_self]
        cases h : selected (nextAxis p.val.1)
        · exact ⟨le_rfl, (hNest _).2.2⟩
        · exact ⟨(hNest _).1, le_rfl⟩
      · obtain ⟨hl, hu⟩ := facePatch_inner_of_other outer inner selected p.val j hj he
        change outer.lower j ≤ (facePatch outer inner selected p.val).lower j ∧
          (facePatch outer inner selected p.val).upper j ≤ outer.upper j
        rw [hl, hu]
        exact ⟨(hNest _).1, (hNest _).2.2⟩
    have h : (patch p).lower j + (early : ℤ) ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + (early : ℤ) ≤ (patch p).upper j := hWalls p j hj
    exact ⟨by have hl := h.1; have hn' := hn.1; omega, h.2.trans hn.2⟩
  · rw [← hRem]
    exact (FiniteRegionTiling.biUnion Finset.univ rem
      (fun _ _ _ _ hn => (hPatchDis hn).mono Finset.sdiff_subset Finset.sdiff_subset)
      (fun p _ => (hQ p).2.2.2.2.2)).union hTile
      ((Finset.disjoint_biUnion_left _ _ _).mpr (fun p _ => (hDirect' p).mono_left Finset.sdiff_subset))

end ContinuousRectangleTilings.StationaryColumnCollar


