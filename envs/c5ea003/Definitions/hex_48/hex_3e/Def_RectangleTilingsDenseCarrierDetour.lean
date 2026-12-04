-- Prove2me | Definitions.hex_48.hex_3e.Def_RectangleTilingsDenseCarrierDetour
-- name    : RectangleTilingsDenseCarrierDetour
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:55.871614+00:00
-- url     : https://prove2.me/theorems/483e9309-5e7f-5cfd-8ed2-eed6021b3dd0
-- title:
--   RectangleTilingsDenseCarrierDetour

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
import Definitions.hex_ab.hex_04.Def_RectangleTilingsDenseIdle
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A sparse detour may pass around a dense carrier still holding particles. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours SparseDetourStages

/-- The entire sparse detour tiles while an actual partially occupied
macro-grid carrier waits. Its empty cells receive positive fillings. -/
theorem exists_denseCarrierDetour_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ), (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (N B0 a g low high : ℕ) (ha : 0 < a)
      (base : HalfOpenLatticeBox 2) (foreign : Boundary a) (carrierAnchor : Site 2) (sizes : Box 2)
      (I : Finset (Offset sizes)) (height : Offset sizes → ℕ) (start : ℤ) (p q : Site 2),
      let B := macroGridBox carrierAnchor a sizes
      let dense := Boundary.macroSubset carrierAnchor a ha sizes I height
      let T := holeTags foreign.anchors
      let O := taggedHole B (square a)
      let H := 5 * (low + high)
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ low + high → 6 * C ≤ g →
      T.card ≤ N → a ≤ B0 → (∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)) →
      StageGeometry C base foreign.anchors (square a) B →
      foreign.Fits base.finsetCells H → (∀ i ∈ I, height i ≤ H) →
      BoundaryMargin a g base p → BoundaryMargin a g base q →
      (∀ i, Int.ModEq (M : ℤ) (p i) (q i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ T, (square a p).SeparatedBy (O t) (isolation N M B0 a g)) →
      (∀ t ∈ T, (square a q).SeparatedBy (O t) (isolation N M B0 a g)) →
      ∃ hFD : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hFD
        let A := Boundary.single a p low
        let Z := Boundary.single a q (H - high)
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi) (stable.append Z ho) ∅ start H := by
  obtain ⟨CI, hCI, hidle⟩ := exists_denseIdle_threshold hP (leastSidePeriod P)
    (fun _ hR => side_dvd_leastSidePeriod hR 0)
  obtain ⟨CM, _, hmove⟩ := exists_positive_sparse_detour_uniform_threshold hP
  let C := max CI CM
  have hIC : CI ≤ C := le_max_left _ _
  have hMC : CM ≤ C := le_max_right _ _
  refine ⟨C, hCI.trans_le hIC, ?_⟩
  intro M hM N B0 a g low high ha base foreign carrierAnchor sizes I height start p q
  dsimp only
  intro hCPeriod hCa hl hh hH hg hcard haB hB0 hG hFit hheight hp hq hpq hroom hIsoP hIsoQ
  let B := macroGridBox carrierAnchor a sizes
  let dense := Boundary.macroSubset carrierAnchor a ha sizes I height
  let T := holeTags foreign.anchors
  let O := taggedHole B (square a)
  let H := 5 * (low + high)
  let indices := I.map (macroCellIndex carrierAnchor a ha sizes).toEmbedding
  have hB : ∀ i, (a : ℤ) ≤ B.upper i - B.lower i := macroGrid_thick carrierAnchor a sizes
  have hG' : StageGeometry CM base foreign.anchors (square a) B := hG.mono hMC
  have hStat : StationaryGeometry CM base T O := by
    refine ⟨hG'.baseThick, hG'.nested, ?_, hG'.lowerGap, hG'.upperGap, hG'.separated⟩
    intro tag htag i
    cases tag with
    | none => exact (Int.ofNat_le.mpr (hMC.trans hCa)).trans (hB i)
    | some t => exact hG'.stationaryThick t (by simpa [T, holeTags] using htag) i
  have hWidths : ∀ t ∈ T, ∀ i, (O t).upper i - (O t).lower i ≤ (B0 : ℤ) := by
    intro tag _ i
    cases tag with
    | none => exact hB0 i
    | some p =>
      change p i + (a : ℤ) - p i ≤ (B0 : ℤ)
      rw [add_sub_cancel_left]
      exact_mod_cast haB
  have hraw := hmove M hM T O N B0 a g low high base start p q (hMC.trans hCPeriod)
    (hMC.trans hCa) (hMC.trans hl) (hMC.trans hh) hH ((Nat.mul_le_mul_left 6 hMC).trans hg)
    hcard hWidths hStat hp hq hpq hroom hIsoP hIsoQ
  change FiniteRegionTiling P (region base.finsetCells
    ((holeTags foreign.anchors).biUnion fun t => (taggedHole B (square a) t).finsetCells)
    (square a p).finsetCells (square a q).finsetCells start H low high) at hraw
  rw [tagged_union] at hraw
  have hBSub : B.finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have hn : B.IsNestedIn base := hG.nested none (by simp [holeTags])
    have hi := (B.mem_finsetCells_iff u).mp hu i
    exact ⟨(hn i).1.trans hi.1, hi.2.trans_le (hn i).2.2⟩
  have hd : dense.footprints = indices.biUnion fun k => (regularBoxCell B a k).finsetCells :=
    Boundary.macroSubset_regular_footprints _ _ _ _ _ _
  have hDB : dense.footprints ⊆ B.finsetCells := by
    rw [hd]
    intro u hu
    obtain ⟨j, _, hju⟩ := Finset.mem_biUnion.mp hu
    exact regularBoxCell_subset B a ha hB j hju
  have hBF : Disjoint B.finsetCells foreign.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hv
    have hsep : B.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some t) (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hsep.disjoint_finsetCells (by positivity)) hu htu
  have hI : 0 ≤ isolation N M B0 a g := by
    have hM0 : 0 < M := (hCI.trans_le hIC).trans_le hCPeriod
    obtain ⟨_, hstride, _⟩ := roundUpMultiple_spec hM0 (((B0 + a + 2 * g + 2 * M : ℕ) : ℤ))
    have hs : 0 ≤ stride M B0 a g := (Int.natCast_nonneg _).trans hstride
    have hn := mul_nonneg (show (0 : ℤ) ≤ (N : ℤ) + 2 by positivity) hs
    unfold isolation
    omega
  have hSqB (x : Site 2) (h : ∀ t ∈ T, (square a x).SeparatedBy (O t) (isolation N M B0 a g)) :
      Disjoint B.finsetCells (square a x).finsetCells :=
    (HalfOpenLatticeBox.SeparatedBy.disjoint_finsetCells
      (h none (by simp [T, holeTags])) hI).symm
  have hSqF (x : Site 2) (h : ∀ t ∈ T, (square a x).SeparatedBy (O t) (isolation N M B0 a g)) :
      Disjoint foreign.footprints (square a x).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hx
    obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hu
    have h' : (square a x).SeparatedBy (square a t) (isolation N M B0 a g) :=
      h (some t) (by simpa [T, holeTags] using ht)
    exact Finset.disjoint_left.mp (h'.disjoint_finsetCells hI) hx htu
  have hTotal : M ∣ H := dvd_mul_of_dvd_right hH 5
  have hWait := hidle B a indices start H (hIC.trans hCa) hB ((leastSidePeriod_dvd hM).trans hTotal)
  rw [← hd] at hWait
  have htil := sparseMotion_fill_denseCarrier base.finsetCells B.finsetCells dense.footprints
    foreign.footprints (square a p).finsetCells (square a q).finsetCells start H low high hBSub hDB
    hBF (hSqB p hIsoP) (hSqB q hIsoQ) hraw hWait
  have hFD : Disjoint foreign.footprints dense.footprints := hBF.symm.mono_right hDB
  let stable := foreign.append dense hFD
  have hStable : stable.Fits base.finsetCells H :=
    Boundary.fits_append ha hFD hFit (Boundary.macroSubset_fits _ _ _ _ _ _ _ _ hBSub hheight)
  have hSep (x : Site 2) (hx : ∀ t ∈ T, (square a x).SeparatedBy (O t) (isolation N M B0 a g)) :
      Disjoint stable.footprints (square a x).finsetCells := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hSqF x hx, (hSqB x hx).mono_left hDB⟩
  have hsub (x : Site 2) (hx : BoundaryMargin a g base x) :
      (square a x).finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have h := ((square a x).mem_finsetCells_iff u).mp hu i
    change x i ≤ u i ∧ u i < x i + (a : ℤ) at h
    have hm := hx i
    exact ⟨by omega, by omega⟩
  have htil' : FiniteRegionTiling P (region base.finsetCells stable.footprints
      (square a p).finsetCells (square a q).finsetCells start H low high) := by
    rw [Boundary.footprints_append, Finset.union_comm]
    exact htil
  have hTime : low + high ≤ H := by dsimp [H]; omega
  obtain ⟨hi, ho, hs, ht, hdis, hpos⟩ := certify_single_particle_motion ha base stable p q start hTime
    hStable (hsub p hp) (hsub q hq) (hSep p hIsoP) (hSep q hIsoQ) htil'
  exact ⟨hFD, hi, ho, ⟨hs, ht, by simp, hdis, by simp, hpos⟩⟩

end ContinuousRectangleTilings.ParticleBoundaryStages


