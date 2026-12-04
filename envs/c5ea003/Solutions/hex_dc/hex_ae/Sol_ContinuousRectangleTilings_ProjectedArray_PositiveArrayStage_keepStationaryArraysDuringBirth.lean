-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage.keepStationaryArraysDuringBirth
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:57:42.366809+00:00
-- url     : https://prove2.me/submissions/1f9165fb-4016-4742-b4be-d05367d1ddb0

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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge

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

/-! Keep existing array carriers through a literal event stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem restrict_reservedColumns
    {base columns : Finset (Site 3)} {A B : ArrayBoundary P movie scale}
    {keep : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (stage : PositiveArrayStage base A B (keep ∪ extrudedRegion movie start height columns) start height)
    (hA : A.Fits (base \ columns) height) (hB : B.Fits (base \ columns) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height columns)) :
    PositiveArrayStage (base \ columns) A B keep start height := by
  have hRestrict := extrudedRegion_sdiff_set movie start height base columns
  refine ⟨hA, hB, ?_, stage.boundaryDisjoint, stage.reserveDisjoint.mono_left Finset.subset_union_left, ?_⟩
  · rw [hRestrict]
    intro u hu
    exact Finset.mem_sdiff.mpr
      ⟨stage.reserveSubset (Finset.mem_union_left _ hu), Finset.disjoint_left.mp hKeep hu⟩
  · rw [hRestrict]
    have he :
        (extrudedRegion movie start height base \ extrudedRegion movie start height columns) \
          (keep ∪ (A.below start ∪ B.above start height)) =
        extrudedRegion movie start height base \
          ((keep ∪ extrudedRegion movie start height columns) ∪ (A.below start ∪ B.above start height)) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact stage.positive

/-- A birth stage can share its movie interval with the exact stored
array inventory in separate literal columns. Only the stored heights
are replaced by representatives modulo M. -/
theorem keepStationaryArraysDuringBirth_p2mProof_989eeed44038
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (stored born : ArrayBoundary P movie scale) (base : Finset (Site 3))
    (start : ℤ) (height : ℕ) (keep : Finset (Site 4)) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ height) (hHeight : (M : ℕ) ≤ height)
    (hInside : stored.footprintSupport ⊆ base)
    (hBorn : born.Fits (base \ stored.footprintSupport) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height stored.footprintSupport))
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (keep ∪ extrudedRegion movie start height stored.footprintSupport) start height) :
    ∃ L R : ArrayBoundary P movie scale,
      L.PhaseMatched (M : ℕ) stored ∧
      R.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq (M : ℕ) (R.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, R.height p = born.height p) ∧
      PositiveArrayStage base L R keep start height := by
  classical
  let W := stored.footprintSupport
  let S := stored.periodicRepresentative M
  have hPhase : stored.PhaseMatched (M : ℕ) S := stored.periodicRepresentative_phase M
  have hSup : S.footprintSupport = W := stored.periodicRepresentative_footprintSupport M
  have hFit (p : ArrayCarrier P) (hp : p ∈ S.carriers) : (S.height p) ≤ height := by
    change stored.height p % (M : ℕ) ≤ height
    exact (Nat.mod_lt _ M.pos).le.trans hHeight
  have hFitS : S.Fits (W \ ∅) height := by
    intro p hp
    refine ⟨hFit p hp, ?_⟩
    rw [Finset.sdiff_empty, ← hSup]
    exact Finset.subset_biUnion_of_mem (fun c => (arrayFootprint movie (S.atom c) scale).finsetCells) hp
  have hRegion : W \ ((∅ : Finset (Site 3)) ∪ S.footprintSupport) = ∅ := by simp [hSup]
  have hWait := constantInventory_of_projected_tiling M S W ∅ start height hM hPeriod
    (Finset.empty_subset _) hFitS (hRegion.symm ▸ FiniteRegionTiling.empty (deleteAxisPalette P movie))
  have hWait0 : PositiveArrayStage W S S ∅ start height := by
    have hz : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by simp [extrudedRegion]
    rwa [hz] at hWait
  have hEmpty : (ArrayBoundary.empty P movie scale).Fits (base \ W) height := by
    intro p hp
    exact (Finset.notMem_empty p hp).elim
  have active := restrict_reservedColumns stage hEmpty hBorn hKeep
  have hApart : Disjoint (base \ W) W := Finset.sdiff_disjoint
  let L := (ArrayBoundary.empty P movie scale).spatialUnion S active.inputFits hWait0.inputFits hApart
  let R := born.spatialUnion S active.outputFits hWait0.outputFits hApart
  have hOut : Disjoint born.carriers S.carriers :=
    ArrayBoundary.disjointCarriers active.outputFits hWait0.outputFits hApart hScale
  have hReadBase : (base \ W) ∪ W = base := Finset.sdiff_union_of_subset hInside
  have hMerged := active.spatialUnion hWait0 hApart hScale
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · change (∅ : Finset (ArrayCarrier P)) ∪ S.carriers = stored.carriers
      rw [Finset.empty_union, ← hPhase.1]
    · intro p hp
      have hp' : p ∈ stored.carriers := by simpa only [L, ArrayBoundary.spatialUnion, ArrayBoundary.empty,
        Finset.empty_union, ← hPhase.1] using hp
      change Nat.ModEq (M : ℕ)
        (if p ∈ (ArrayBoundary.empty P movie scale).carriers then (ArrayBoundary.empty P movie scale).height p
          else S.height p) (stored.height p)
      simp only [ArrayBoundary.empty, Finset.notMem_empty, if_false]
      exact (hPhase.2 p hp').symm
  · change born.carriers ∪ S.carriers = stored.carriers ∪ born.carriers
    rw [← hPhase.1, Finset.union_comm]
  · intro p hp
    have hp' : p ∈ S.carriers := hPhase.1 ▸ hp
    have hn := fun hb => Finset.disjoint_left.mp hOut hb hp'
    change Nat.ModEq (M : ℕ) (if p ∈ born.carriers then born.height p else S.height p) _
    rw [if_neg hn]
    exact (hPhase.2 p hp).symm
  · intro p hp
    change (if p ∈ born.carriers then born.height p else S.height p) = born.height p
    exact if_pos hp
  · change PositiveArrayStage ((base \ W) ∪ W) L R (keep ∪ ∅) start height at hMerged
    rwa [hReadBase, Finset.union_empty] at hMerged

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage.keepStationaryArraysDuringBirth_p2mProof_989eeed44038 := @ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage.keepStationaryArraysDuringBirth_p2mProof_989eeed44038
