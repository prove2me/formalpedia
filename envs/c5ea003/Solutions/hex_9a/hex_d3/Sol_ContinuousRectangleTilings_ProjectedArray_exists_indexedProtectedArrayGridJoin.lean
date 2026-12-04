-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_indexedProtectedArrayGridJoin
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:57:39.830346+00:00
-- url     : https://prove2.me/submissions/78ad392b-8e5e-4352-b094-a45b1b3897a5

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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins

/-! Simultaneous movie stages in disjoint projected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {height : ℕ}

private theorem positiveFootprint (p : ArrayCarrier P) (hScale : 0 < scale) :
    p.2 ∈ (arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).finsetCells := by
  apply ((arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).mem_finsetCells_iff _).mpr
  intro j
  change p.2 j ≤ p.2 j ∧ p.2 j < p.2 j + ((scale * (deleteAxisBox movie p.1.val j : ℕ) : ℕ) : ℤ)
  exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie p.1.val j).pos)⟩

theorem disjointCarriers {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) : Disjoint A.carriers B.carriers := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hm := positiveFootprint (movie := movie) p hScale
  exact Finset.disjoint_left.mp hApart ((hA p hp).2 hm) ((hB p hq).2 hm)



private theorem spatialUnion_atom_left {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.spatialUnion B hA hB hApart).atom p = A.atom p := by
  simp only [atom, spatialUnion, if_pos hp]

private theorem spatialUnion_atom_right {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) {p : ArrayCarrier P} (hp : p ∈ B.carriers) :
    (A.spatialUnion B hA hB hApart).atom p = B.atom p := by
  have hn : p ∉ A.carriers := fun ha => Finset.disjoint_left.mp (disjointCarriers hA hB hApart hScale) ha hp
  simp only [atom, spatialUnion, if_neg hn]

theorem spatialUnion_fits {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) : (A.spatialUnion B hA hB hApart).Fits (base₁ ∪ base₂) height := by
  intro p hp
  change p ∈ A.carriers ∪ B.carriers at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have h := hA p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_left hA hB hApart hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_left⟩
  · have h := hB p hp
    change ((A.spatialUnion B hA hB hApart).atom p).height ≤ height ∧ _
    rw [spatialUnion_atom_right hA hB hApart hScale hp]
    exact ⟨h.1, h.2.trans Finset.subset_union_right⟩

private theorem spatialUnion_regions {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (F : Atom P → Finset (Site 4)) :
    (A.spatialUnion B hA hB hApart).carriers.biUnion (fun p => F ((A.spatialUnion B hA hB hApart).atom p)) =
      A.carriers.biUnion (fun p => F (A.atom p)) ∪ B.carriers.biUnion (fun p => F (B.atom p)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp, hu⟩
    change p ∈ A.carriers ∪ B.carriers at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, (spatialUnion_atom_left hA hB hApart hp) ▸ hu⟩
    · exact Or.inr ⟨p, hp, (spatialUnion_atom_right hA hB hApart hScale hp) ▸ hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, (spatialUnion_atom_left hA hB hApart hp).symm ▸ hu⟩
    · exact ⟨p, Finset.mem_union_right _ hp, (spatialUnion_atom_right hA hB hApart hScale hp).symm ▸ hu⟩

theorem spatialUnion_below {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).below start = A.below start ∪ B.below start :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie start a.height (arrayFootprint movie a scale).finsetCells)

theorem spatialUnion_above {A B : ArrayBoundary P movie scale}
    (hA : A.Fits base₁ height) (hB : B.Fits base₂ height) (hApart : Disjoint base₁ base₂)
    (hScale : 0 < scale) (start : ℤ) :
    (A.spatialUnion B hA hB hApart).above start height = A.above start height ∪ B.above start height :=
  spatialUnion_regions hA hB hApart hScale (fun a =>
    extrudedRegion movie (start + (a.height : ℤ)) (height - a.height) (arrayFootprint movie a scale).finsetCells)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
variable {base₁ base₂ : Finset (Site 3)} {start : ℤ} {height : ℕ}
variable {a b c d : ArrayBoundary P movie scale} {R S : Finset (Site 4)}

/-- An active array room may run at the same time as unrelated waiting
arrays. Each side of the projected partition retains its own outlets. -/
theorem spatialUnion (L : PositiveArrayStage base₁ a b R start height)
    (U : PositiveArrayStage base₂ c d S start height)
    (hApart : Disjoint base₁ base₂) (hScale : 0 < scale) :
    PositiveArrayStage (base₁ ∪ base₂)
      (a.spatialUnion c L.inputFits U.inputFits hApart)
      (b.spatialUnion d L.outputFits U.outputFits hApart) (R ∪ S) start height := by
  let X := extrudedRegion movie start height base₁
  let Y := extrudedRegion movie start height base₂
  have hBase : extrudedRegion movie start height (base₁ ∪ base₂) = X ∪ Y := by
    ext u
    simp only [X, Y, mem_extrudedRegion, Finset.mem_union]
    tauto
  have hXY : Disjoint X Y := extrudedRegion_disjoint movie start height hApart
  have hA := ArrayBoundary.below_subset L.inputFits start
  have hB := ArrayBoundary.above_subset L.outputFits start
  have hC := ArrayBoundary.below_subset U.inputFits start
  have hD := ArrayBoundary.above_subset U.outputFits start
  have hLeft : R ∪ (a.below start ∪ b.above start height) ⊆ X :=
    Finset.union_subset L.reserveSubset (Finset.union_subset hA hB)
  have hRight : S ∪ (c.below start ∪ d.above start height) ⊆ Y :=
    Finset.union_subset U.reserveSubset (Finset.union_subset hC hD)
  refine ⟨ArrayBoundary.spatialUnion_fits L.inputFits U.inputFits hApart hScale,
    ArrayBoundary.spatialUnion_fits L.outputFits U.outputFits hApart hScale, ?_, ?_, ?_, ?_⟩
  · rw [hBase]
    exact Finset.union_subset (L.reserveSubset.trans Finset.subset_union_left)
      (U.reserveSubset.trans Finset.subset_union_right)
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.boundaryDisjoint, hXY.mono hA hD⟩,
      Finset.disjoint_union_right.mpr ⟨hXY.symm.mono hC hB, U.boundaryDisjoint⟩⟩
  · rw [ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    rw [show (a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height) =
      (a.below start ∪ b.above start height) ∪ (c.below start ∪ d.above start height) by ac_rfl]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨L.reserveDisjoint,
      hXY.mono L.reserveSubset (Finset.union_subset hC hD)⟩, Finset.disjoint_union_right.mpr
      ⟨hXY.symm.mono U.reserveSubset (Finset.union_subset hA hB), U.reserveDisjoint⟩⟩
  · rw [hBase, ArrayBoundary.spatialUnion_below _ _ _ hScale, ArrayBoundary.spatialUnion_above _ _ _ hScale]
    let XL := R ∪ (a.below start ∪ b.above start height)
    let YR := S ∪ (c.below start ∪ d.above start height)
    have hPart : (X ∪ Y) \ (XL ∪ YR) = (X \ XL) ∪ (Y \ YR) := by
      ext u
      have hX : u ∈ XL → u ∈ X := fun h => hLeft h
      have hY : u ∈ YR → u ∈ Y := fun h => hRight h
      have hDis : u ∈ X → u ∉ Y := fun h => Finset.disjoint_left.mp hXY h
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hR : (R ∪ S) ∪ ((a.below start ∪ c.below start) ∪ (b.above start height ∪ d.above start height)) =
        XL ∪ YR := by
      dsimp only [XL, YR]
      ac_rfl
    rw [hR, hPart]
    exact L.positive.union U.positive (hXY.mono Finset.sdiff_subset Finset.sdiff_subset)

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray

end

/-! Combine all simultaneous array rooms into a single exact array stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {start : ℤ} {height : ℕ}

/-- Independent positive rooms give one stage with the literal union of
the placed interfaces and outlets. The interface readback is available
both as a region and carrier-by-carrier. -/
theorem exists_spatialBiUnion {ι : Type*} (I : Finset ι) (base : ι → Finset (Site 3))
    (A B : ι → ArrayBoundary P movie scale) (R : ι → Finset (Site 4))
    (hApart : (I : Set ι).PairwiseDisjoint base) (hScale : 0 < scale)
    (hStage : ∀ j ∈ I, PositiveArrayStage (base j) (A j) (B j) (R j) start height) :
    ∃ X Y : ArrayBoundary P movie scale,
      X.carriers = I.biUnion (fun j => (A j).carriers) ∧
      Y.carriers = I.biUnion (fun j => (B j).carriers) ∧
      (∀ j ∈ I, ∀ p ∈ (A j).carriers, X.height p = (A j).height p) ∧
      (∀ j ∈ I, ∀ p ∈ (B j).carriers, Y.height p = (B j).height p) ∧
      PositiveArrayStage (I.biUnion base) X Y (I.biUnion R) start height := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let E := ArrayBoundary.empty P movie scale
    have hl : E.below start = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
    have hu : E.above start height = ∅ := by simp [E, ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
    have he : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by
      ext u
      simp [mem_extrudedRegion]
    refine ⟨E, E, by simp [E, ArrayBoundary.empty], by simp [E, ArrayBoundary.empty], by simp, by simp, ?_⟩
    simp only [Finset.biUnion_empty]
    refine ⟨by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty],
      by simp [E, ArrayBoundary.Fits, ArrayBoundary.empty], Finset.empty_subset _, ?_, by simp, ?_⟩
    · simp [hl, hu]
    · simpa [he, hl, hu] using FiniteRegionTiling.empty P
  | @insert j I hj ih =>
    have hNewApart : Disjoint (base j) (I.biUnion base) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨k, hk, huv⟩ := Finset.mem_biUnion.mp hv
      have hk' : j ≠ k := fun he => hj (he.symm ▸ hk)
      exact Finset.disjoint_left.mp (hApart (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hk) hk') hu huv
    obtain ⟨X, Y, hX, hY, hHX, hHY, ht⟩ := ih
      (fun _ hp _ hq hn => hApart (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq) hn)
      (fun k hk => hStage k (Finset.mem_insert_of_mem hk))
    let L := hStage j (Finset.mem_insert_self _ _)
    let X' := (A j).spatialUnion X L.inputFits ht.inputFits hNewApart
    let Y' := (B j).spatialUnion Y L.outputFits ht.outputFits hNewApart
    have keep {U V : ArrayBoundary P movie scale} {area : Finset (Site 3)}
        (hU : U.Fits (base j) height) (hV : V.Fits area height) (hD : Disjoint (base j) area)
        (p : ArrayCarrier P) (hVmem : p ∈ V.carriers) : p ∉ U.carriers := by
      intro hUmem
      exact Finset.disjoint_left.mp (ArrayBoundary.disjointCarriers hU hV hD hScale) hUmem hVmem
    refine ⟨X', Y', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [X', ArrayBoundary.spatialUnion, Finset.biUnion_insert, hX]
    · simp only [Y', ArrayBoundary.spatialUnion, Finset.biUnion_insert, hY]
    · intro k hk p hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [X', ArrayBoundary.spatialUnion, hp]
      · have hm : p ∈ X.carriers := by rw [hX]; exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
        have hn := keep L.inputFits ht.inputFits hNewApart p hm
        simp [X', ArrayBoundary.spatialUnion, hn, hHX k hk p hp]
    · intro k hk p hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [Y', ArrayBoundary.spatialUnion, hp]
      · have hm : p ∈ Y.carriers := by rw [hY]; exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
        have hn := keep L.outputFits ht.outputFits hNewApart p hm
        simp [Y', ArrayBoundary.spatialUnion, hn, hHY k hk p hp]
    · simpa only [Finset.biUnion_insert, X', Y'] using L.spatialUnion ht hNewApart hScale

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

/-! Periodic array strips exactly cover a rectangular machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem arrayGridStrip_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).lower axis = B.lower axis + (s : ℤ) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).upper axis = B.lower axis + ((s : ℤ) + 1) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]





theorem arrayGridStrips_pairwiseDisjoint (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width count : ℕ) :
    Pairwise (fun s t : Fin count =>
      Disjoint (arrayGridStrip B axis width s.val).finsetCells
        (arrayGridStrip B axis width t.val).finsetCells) := by
  have order (s t : Fin count) (h : s.val < t.val) :
      (arrayGridStrip B axis width s.val).upper axis ≤ (arrayGridStrip B axis width t.val).lower axis := by
    rw [arrayGridStrip_upper, arrayGridStrip_lower]
    have hStep : (s.val : ℤ) + 1 ≤ (t.val : ℤ) := by omega
    have hMul := mul_le_mul_of_nonneg_right hStep (Int.natCast_nonneg width)
    omega
  intro s t hn
  have hne : s.val ≠ t.val := fun h => hn (Fin.ext h)
  apply Finset.disjoint_left.mpr
  intro u hs ht
  have hS := ((arrayGridStrip B axis width s.val).mem_finsetCells_iff _).mp hs axis
  have hT := ((arrayGridStrip B axis width t.val).mem_finsetCells_iff _).mp ht axis
  rcases lt_or_gt_of_ne hne with h | h
  · exact hS.2.not_ge ((order s t h).trans hT.1)
  · exact hT.2.not_ge ((order t s h).trans hS.1)

theorem arrayGridStrips_cover (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width count : ℕ)
    (hWidth : 0 < width)
    (hB : B.upper axis = B.lower axis + (count : ℤ) * (width : ℤ)) :
    (Finset.univ : Finset (Fin count)).biUnion (fun s => (arrayGridStrip B axis width s.val).finsetCells) =
      B.finsetCells := by
  ext u
  have hW : (0 : ℤ) < (width : ℤ) := by exact_mod_cast hWidth
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    apply (B.mem_finsetCells_iff _).mpr
    intro j
    have h := ((arrayGridStrip B axis width s.val).mem_finsetCells_iff _).mp hs j
    by_cases he : j = axis
    · subst j
      rw [arrayGridStrip_lower, arrayGridStrip_upper] at h
      have hl := mul_nonneg (Int.natCast_nonneg s.val) hW.le
      have hu := mul_le_mul_of_nonneg_right (show (s.val : ℤ) + 1 ≤ count by omega) hW.le
      rw [hB]
      constructor <;> omega
    · simpa [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h
  · intro hu
    have h := (B.mem_finsetCells_iff _).mp hu
    let z := u axis - B.lower axis
    let q := z / (width : ℤ)
    have hz : 0 ≤ z := sub_nonneg.mpr (h axis).1
    have hq : 0 ≤ q := Int.ediv_nonneg hz hW.le
    have hqWidth : q * (width : ℤ) ≤ z := Int.ediv_mul_le _ hW.ne'
    have hUp : z < (q + 1) * (width : ℤ) := by
      have hrem := Int.emod_lt_of_pos z hW
      have he := Int.mul_ediv_add_emod z (width : ℤ)
      dsimp only [q]
      rw [add_mul, one_mul]
      rw [mul_comm (z / (width : ℤ))]
      omega
    have hTotal : z < (count : ℤ) * (width : ℤ) := by
      have hh := (h axis).2
      rw [hB] at hh
      exact sub_lt_iff_lt_add'.mpr hh
    have hQcount : q < count := by
      by_contra! hn
      exact hTotal.not_ge ((mul_le_mul_of_nonneg_right hn hW.le).trans hqWidth)
    let f : Fin count := ⟨q.toNat, by exact_mod_cast (Int.toNat_of_nonneg hq).symm ▸ hQcount⟩
    refine ⟨f, ((arrayGridStrip B axis width f.val).mem_finsetCells_iff _).mpr ?_⟩
    intro j
    by_cases he : j = axis
    · subst j
      rw [arrayGridStrip_lower, arrayGridStrip_upper, show (f.val : ℤ) = q from Int.toNat_of_nonneg hq]
      change 0 ≤ u axis - B.lower axis at hz
      change q * (width : ℤ) ≤ u axis - B.lower axis at hqWidth
      change u axis - B.lower axis < (q + 1) * (width : ℤ) at hUp
      omega
    · simpa [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h j

end ContinuousRectangleTilings.ProjectedArray

end

/-! Spatially join protected neutral rows and literal waiting rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

/-- Once the active neutral rows have been compiled jointly, their
protected ports are kept verbatim while waiting/zero rows and actual
array carrier keys are assembled over the complete grid partition. -/
theorem exists_indexedProtectedArrayGridJoin_p2mProof_744af18ba0f9 {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ)
    (start : ℤ) (H : ℕ) (A Z : Fin rows → ArrayBoundary P movie scale)
    (ports : Fin rows → Finset (Site 4)) (hScale : 0 < scale) (hWidth : 0 < width)
    (hOuter : B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ))
    (hA : ∀ q, (A q).carriers = if (mode q).isSome then ∅ else
      (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hZ : ∀ q, (Z q).carriers = (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hReadA : ∀ q p, p ∈ I.filter (fun p => label p = q) → mode q = none →
      (A q).height (a p).carrier = (a p).height)
    (hReadZ : ∀ q p, p ∈ I.filter (fun p => label p = q) →
      (Z q).height (a p).carrier = (mode q).getD (a p).height)
    (hStages : ∀ q, PositiveArrayStage (arrayGridStrip B axis width q.val).finsetCells
      (A q) (Z q) (ports q) start H) :
    ∃ Aall Zall : ArrayBoundary P movie scale,
      Aall.carriers = (I.filter fun p => mode (label p) = none).image (fun p => (a p).carrier) ∧
      Zall.carriers = I.image (fun p => (a p).carrier) ∧
      (∀ p ∈ I, mode (label p) = none → Aall.height (a p).carrier = (a p).height) ∧
      (∀ p ∈ I, Zall.height (a p).carrier = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells Aall Zall (Finset.univ.biUnion ports) start H := by
  let C (q : Fin rows) := arrayGridStrip B axis width q.val
  let row (q : Fin rows) := I.filter fun p => label p = q
  let key (p : ι) := (a p).carrier
  obtain ⟨Aall, Zall, hAllIn, hAllOut, hHA, hHZ, hStage⟩ :=
    PositiveArrayStage.exists_spatialBiUnion (Finset.univ : Finset (Fin rows)) (fun q => (C q).finsetCells)
      A Z ports (fun {_} _ {_} _ hn => arrayGridStrips_pairwiseDisjoint B axis width rows hn)
      hScale (fun q _ => hStages q)
  have hCover : (Finset.univ : Finset (Fin rows)).biUnion (fun q => (C q).finsetCells) = B.finsetCells :=
    arrayGridStrips_cover B axis width rows hWidth hOuter
  rw [hCover] at hStage
  refine ⟨Aall, Zall, ?_, ?_, ?_, ?_, hStage⟩
  · rw [hAllIn]
    ext u
    constructor
    · intro hu
      obtain ⟨q, _, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hA q] at hu
      cases he : mode q with
      | none =>
        have hh : u ∈ (row q).image key := by simpa only [he, Option.isSome_none, Bool.false_eq_true, if_false] using hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
        have hm := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hm.1, (congrArg mode hm.2).trans he⟩, rfl⟩
      | some k => simp [he] at hu
    · intro hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hm := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨label p, Finset.mem_univ _, ?_⟩
      rw [hA (label p)]
      simpa only [hm.2, Option.isSome_none, Bool.false_eq_true, if_false] using
        Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨hm.1, rfl⟩ : p ∈ row (label p))
  · rw [hAllOut]
    ext u
    constructor
    · intro hu
      obtain ⟨q, _, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hZ q] at hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem key (Finset.mem_filter.mp hp).1
    · intro hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_biUnion.mpr ⟨label p, Finset.mem_univ _, ?_⟩
      rw [hZ (label p)]
      exact Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨hp, rfl⟩)
  · intro p hp hm
    have hr : p ∈ row (label p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hMem : key p ∈ (A (label p)).carriers := by
      rw [hA (label p), hm]
      simpa only [Option.isSome_none, Bool.false_eq_true, if_false] using Finset.mem_image_of_mem key hr
    exact (hHA (label p) (Finset.mem_univ _) _ hMem).trans (hReadA (label p) p hr hm)
  · intro p hp
    have hr : p ∈ row (label p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hMem : key p ∈ (Z (label p)).carriers := by rw [hZ (label p)]; exact Finset.mem_image_of_mem key hr
    exact (hHZ (label p) (Finset.mem_univ _) _ hMem).trans (hReadZ (label p) p hr)

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_indexedProtectedArrayGridJoin_p2mProof_744af18ba0f9 := @ContinuousRectangleTilings.ProjectedArray.exists_indexedProtectedArrayGridJoin_p2mProof_744af18ba0f9
