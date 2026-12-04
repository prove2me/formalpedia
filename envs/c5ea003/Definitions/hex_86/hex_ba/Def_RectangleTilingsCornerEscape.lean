-- Prove2me | Definitions.hex_86.hex_ba.Def_RectangleTilingsCornerEscape
-- name    : RectangleTilingsCornerEscape
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:35:28.070807+00:00
-- url     : https://prove2.me/theorems/86baadf6-e3b4-50cc-810f-44c65e2db6cd
-- title:
--   RectangleTilingsCornerEscape

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_ab.hex_04.Def_RectangleTilingsDenseIdle

/-!
# Positive escape from a lower-corner carrier

The remaining occupied macro cells wait while the selected square makes
its second, tangential move. The sweep may start at the outer face.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open TypedParticle SparseDetours SparseDetourStages



namespace SparseDetourStages

/-- Add a new sweep to the stationary holes of an existing punctured
background, retaining its old carrier as an additional stationary hole. -/
theorem StageGeometry.add_sweep {ι : Type} {C : ℕ} {base B W : HalfOpenLatticeBox 2}
    {T : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    (G : StageGeometry C base T O B) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (hW : W.IsNestedIn base)
    (hlo : ∀ i, W.lower i = base.lower i ∨ (C : ℤ) ≤ W.lower i - base.lower i)
    (hhi : ∀ i, W.upper i = base.upper i ∨ (C : ℤ) ≤ base.upper i - W.upper i)
    (hclear : ∀ t ∈ holeTags T, W.SeparatedBy (taggedHole B O t) (6 * (C : ℤ))) :
    StageGeometry C base (holeTags T) (taggedHole B O) W := by
  refine ⟨G.baseThick, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    cases t with
    | none => exact hW
    | some t => exact G.nested t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hB
    | some t => exact G.stationaryThick t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hlo
    | some t => exact G.lowerGap t (by simpa [holeTags] using ht)
  · intro t ht
    cases t with
    | none => exact hhi
    | some t => exact G.upperGap t (by simpa [holeTags] using ht)
  · intro t ht s hs hne
    cases t with
    | none =>
      cases s with
      | none => exact (hne rfl).elim
      | some s => exact hclear s (by simpa [holeTags] using hs)
    | some t =>
      cases s with
      | none =>
        obtain ⟨i, hi | hi⟩ := hclear t (by simpa [holeTags] using ht)
        · exact ⟨i, Or.inr hi⟩
        · exact ⟨i, Or.inl hi⟩
      | some s =>
        exact G.separated t (by simpa [holeTags] using ht) s (by simpa [holeTags] using hs)
          (fun he => hne (congrArg some he))

end SparseDetourStages

namespace ParticleBoundaryStages

private theorem square_nested_swept (a : ℕ) (q r : Site 2) :
    (square a q).IsNestedIn (sweptRectangle a q r) := by
  intro i
  change min (q i) (r i) ≤ q i ∧ q i ≤ q i + (a : ℤ) ∧
    q i + (a : ℤ) ≤ max (q i) (r i) + (a : ℤ)
  have h := le_max_left (q i) (r i)
  exact ⟨min_le_left _ _, le_add_of_nonneg_right (Int.natCast_nonneg _), by omega⟩

/-- A straight isolated sweep, possibly touching a base face, gives
positive stages in both directions with a fixed occupied macro array. -/
theorem exists_denseCarrierStraight_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrier : Site 2) (sizes : Box 2) (I : Finset (Offset sizes)) (height : Offset sizes → ℕ)
      (low high : ℕ) (start : ℤ) (q r : Site 2),
      let B := macroGridBox carrier a sizes
      let dense := Boundary.macroSubset carrier a ha sizes I height
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H →
      (q 0 = r 0 ∨ q 1 = r 1) → (∀ i, Int.ModEq (M : ℤ) (q i) (r i)) →
      StageGeometry C base (holeTags foreign.anchors) (taggedHole B (square a))
        (sweptRectangle a q r) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a q low
        let Z := Boundary.single a r low
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi)
            (stable.append Z ho) ∅ start H ∧
          PositiveBoundaryStage P base.finsetCells (stable.append Z ho)
            (stable.append A hi) ∅ start H := by
  obtain ⟨CI, hCI, hidle⟩ := exists_denseIdle_threshold hP (leastSidePeriod P)
    (fun _ hR => side_dvd_leastSidePeriod hR 0)
  obtain ⟨CM, _, hmotion⟩ := exists_straight_square_stage_uniform_threshold hP
  let C := max CI CM
  have hIC : CI ≤ C := le_max_left _ _
  have hMC : CM ≤ C := le_max_right _ _
  refine ⟨C, hCI.trans_le hIC, ?_⟩
  intro M hM base a ha foreign carrier sizes I height low high start q r
  dsimp only
  intro hPeriod haC hl hh hH hstraight hres G hFit hheight
  let H := low + high
  let B := macroGridBox carrier a sizes
  let W := sweptRectangle a q r
  let dense := Boundary.macroSubset carrier a ha sizes I height
  let tags := holeTags foreign.anchors
  let O := taggedHole B (square a)
  let indices := I.map (macroCellIndex carrier a ha sizes).toEmbedding
  have hC0 : (0 : ℤ) ≤ 6 * (C : ℤ) := by positivity
  have hWidth := macroGrid_thick carrier a sizes
  have hW : W.IsNestedIn base := G.nested none (by simp [holeTags])
  have hSB : W.SeparatedBy B (6 * (C : ℤ)) :=
    G.separated none (by simp [holeTags]) (some none) (by simp [holeTags]) (by simp)
  have hBSub : B.finsetCells ⊆ base.finsetCells :=
    (G.nested (some none) (by simp [holeTags])).finsetCells_subset
  have hDCells : dense.footprints = indices.biUnion fun k => (regularBoxCell B a k).finsetCells :=
    Boundary.macroSubset_regular_footprints _ _ _ _ _ _
  have hDB : dense.footprints ⊆ B.finsetCells := by
    rw [hDCells]
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    exact regularBoxCell_subset B a ha hWidth j hj
  have hBF : Disjoint B.finsetCells foreign.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hv
    have hs : B.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      G.separated (some none) (by simp [holeTags]) (some (some t))
        (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells hC0) hu htu
  have hWF : Disjoint W.finsetCells foreign.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hv
    have hs : W.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      G.separated none (by simp [holeTags]) (some (some t))
        (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells hC0) hu htu
  have hq : (square a q).finsetCells ⊆ W.finsetCells := (square_nested_swept a q r).finsetCells_subset
  have hr : (square a r).finsetCells ⊆ W.finsetCells := by
    change (square a r).finsetCells ⊆ (sweptRectangle a q r).finsetCells
    rw [sweptRectangle_comm]
    exact (square_nested_swept a r q).finsetCells_subset
  have hWait := hidle B a indices start H (hIC.trans haC) hWidth ((leastSidePeriod_dvd hM).trans hH)
  rw [← hDCells] at hWait
  have hMove := hmotion M hM base tags O a low high start q r
    (hMC.trans hPeriod) (hMC.trans haC) (hMC.trans hl) (hMC.trans hh) hH hstraight hres (G.mono hMC)
  have hG' : StageGeometry C base tags O (sweptRectangle a r q) := by rwa [sweptRectangle_comm]
  have hBack := hmotion M hM base tags O a low high start r q
    (hMC.trans hPeriod) (hMC.trans haC) (hMC.trans hl) (hMC.trans hh) hH
      (hstraight.imp Eq.symm Eq.symm) (fun i => (hres i).symm) (hG'.mono hMC)
  dsimp only [tags, O] at hMove hBack
  rw [tagged_union] at hMove hBack
  have hf : Disjoint foreign.footprints dense.footprints := hBF.symm.mono_right hDB
  let stable := foreign.append dense hf
  have hStable : stable.Fits base.finsetCells H :=
    Boundary.fits_append ha hf hFit (Boundary.macroSubset_fits _ _ _ _ _ _ _ _ hBSub hheight)
  have hBW := (hSB.disjoint_finsetCells hC0).symm
  have hd {v : Site 2} (hv : (square a v).finsetCells ⊆ W.finsetCells) :
      Disjoint stable.footprints (square a v).finsetCells := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hWF.symm.mono_right hv,
      (hBW.mono_left hDB).mono_right hv⟩
  have hPositive {x y : Site 2} (hx : (square a x).finsetCells ⊆ W.finsetCells)
      (hy : (square a y).finsetCells ⊆ W.finsetCells)
      (hT : FiniteRegionTiling P (region base.finsetCells (B.finsetCells ∪ foreign.footprints)
        (square a x).finsetCells (square a y).finsetCells start H low high)) :
      ∃ hi : Disjoint stable.footprints (Boundary.single a x low).footprints,
        ∃ ho : Disjoint stable.footprints (Boundary.single a y low).footprints,
          PositiveBoundaryStage P base.finsetCells
            (stable.append (Boundary.single a x low) hi)
            (stable.append (Boundary.single a y low) ho) ∅ start H := by
    have htil := sparseMotion_fill_denseCarrier base.finsetCells B.finsetCells dense.footprints
      foreign.footprints (square a x).finsetCells (square a y).finsetCells start H low high
      hBSub hDB hBF (hBW.mono_right hx) (hBW.mono_right hy) hT hWait
    have htil' : FiniteRegionTiling P (region base.finsetCells stable.footprints
        (square a x).finsetCells (square a y).finsetCells start H low high) := by
      dsimp only [stable]
      simpa only [Boundary.footprints_append, Finset.union_comm] using htil
    have hEnd : H - high = low := by dsimp [H]; omega
    obtain ⟨hi, ho, hfi, hfo, hdis, hpos⟩ := certify_single_particle_motion ha base stable x y start
      (le_refl H) hStable (hx.trans hW.finsetCells_subset) (hy.trans hW.finsetCells_subset)
      (hd hx) (hd hy) htil'
    simp only [hEnd] at ho hfo hdis hpos
    exact ⟨hi, ho, ⟨hfi, hfo, by simp, hdis, by simp, hpos⟩⟩
  obtain ⟨hi, ho, hgo⟩ := hPositive hq hr hMove
  obtain ⟨_, _, hret⟩ := hPositive hr hq hBack
  exact ⟨hf, hi, ho, hgo, hret⟩

end ParticleBoundaryStages

namespace TypedParticle

/-- One finite protected box for both moves at a lower corner. -/
def cornerEscapeWorkspace (B : HalfOpenLatticeBox 2) (a M g S : ℕ) : HalfOpenLatticeBox 2 :=
  ⟨B.lower, ![B.upper 0 + (max a S : ℕ) + (a : ℤ) + (M : ℤ),
    B.upper 1 + (g : ℤ) + (a : ℤ) + (M : ℤ)]⟩

def cornerHorizontal (p : Site 2) (D : ℕ) : Site 2 := p + Pi.single 0 (D : ℤ)

def cornerEscaped (p : Site 2) (D V : ℕ) : Site 2 := cornerHorizontal p D + Pi.single 1 (V : ℤ)

theorem cornerEscaped_modEq {M D V : ℕ} (p : Site 2) (hD : M ∣ D) (hV : M ∣ V)
    (i : Fin 2) : Int.ModEq (M : ℤ) (p i) (cornerEscaped p D V i) := by
  apply Int.modEq_iff_dvd.mpr
  fin_cases i
  · change (M : ℤ) ∣ cornerEscaped p D V 0 - p 0
    simpa [cornerEscaped, cornerHorizontal, Pi.single_eq_of_ne] using
      (Int.natCast_dvd_natCast.mpr hD)
  · change (M : ℤ) ∣ cornerEscaped p D V 1 - p 1
    simpa [cornerEscaped, cornerHorizontal, Pi.single_eq_of_ne] using
      (Int.natCast_dvd_natCast.mpr hV)

structure CornerEscapeGeometry {ι : Type} (C a M g S : ℕ)
    (base B : HalfOpenLatticeBox 2) (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (p : Site 2) (D V : ℕ) : Prop where
  horizontal_period : M ∣ D
  vertical_period : M ∣ V
  horizontal_clear : B.upper 0 + (S : ℤ) ≤ cornerHorizontal p D 0
  horizontal_thick : (a : ℤ) ≤ cornerHorizontal p D 0 + (a : ℤ) - B.upper 0
  horizontal_stage : StageGeometry C base T O
    (B.axisSlab 0 (B.lower 0) (cornerHorizontal p D 0 + (a : ℤ)))
  horizontal_workspace : (B.axisSlab 0 (B.lower 0) (cornerHorizontal p D 0 + (a : ℤ))).IsNestedIn
    (cornerEscapeWorkspace B a M g S)
  vertical_stage : StageGeometry C base (holeTags T) (taggedHole B O)
    (sweptRectangle a (cornerHorizontal p D) (cornerEscaped p D V))
  vertical_workspace : (sweptRectangle a (cornerHorizontal p D) (cornerEscaped p D V)).IsNestedIn
    (cornerEscapeWorkspace B a M g S)
  escaped_margin : BoundaryMargin a g base (cornerEscaped p D V)
  escaped_clear : ∀ t ∈ holeTags T,
    (square a (cornerEscaped p D V)).SeparatedBy (taggedHole B O t) (S : ℤ)





end TypedParticle

namespace ParticleBoundaryStages





end ParticleBoundaryStages

end ContinuousRectangleTilings


