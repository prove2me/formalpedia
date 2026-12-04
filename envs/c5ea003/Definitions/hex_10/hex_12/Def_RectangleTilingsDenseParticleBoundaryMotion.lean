-- Prove2me | Definitions.hex_10.hex_12.Def_RectangleTilingsDenseParticleBoundaryMotion
-- name    : RectangleTilingsDenseParticleBoundaryMotion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:56.07448+00:00
-- url     : https://prove2.me/theorems/10123d03-232e-53bb-a148-6412d16f9a52
-- title:
--   RectangleTilingsDenseParticleBoundaryMotion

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
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_2a.Def_RectangleTilingsDenseMotionStage
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_41.hex_ed.Def_RectangleTilingsAmbientDenseMotion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A dense extraction stage with exact typed particle boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours SparseDetourStages

/-- An extreme macro-square can leave its carrier for an isolated anchor.
The stable particles have their original anchors and literal types. -/
theorem exists_macro_extraction_boundary_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (foreign : Boundary a) (carrierAnchor : Site 2) (sizes : Box 2) (axis : Fin 2)
      (occupied : Finset (Offset sizes)) (source : Offset sizes) (height : Offset sizes → ℕ)
      (D low high : ℕ) (start : ℤ),
      let B := macroGridBox carrierAnchor a sizes
      let p := macroCellAnchor carrierAnchor a source
      let q := p + Pi.single axis (D : ℤ)
      let E := B.axisSlab axis (B.lower axis) (q axis + (a : ℤ))
      let dense := Boundary.macroSubset carrierAnchor a ha sizes occupied height
      let H := low + high
      StageGeometry C base foreign.anchors (square a) E →
      C ≤ a → (a : ℤ) ≤ q axis + (a : ℤ) - B.upper axis → B.upper axis ≤ q axis →
      M ∣ D → C ≤ low → C ≤ high → M ∣ H → source ∉ occupied →
      (∀ o ∈ occupied, (o axis).val ≤ (source axis).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ occupied, height o ≤ H) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let l := Boundary.single a p low
        let r := Boundary.single a q low
        ∃ hsl : Disjoint stable.footprints l.footprints,
          ∃ hsr : Disjoint stable.footprints r.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append l hsl) (stable.append r hsr) ∅ start H ∧
          PositiveBoundaryStage P base.finsetCells (stable.append r hsr) (stable.append l hsl) ∅ start H := by
  obtain ⟨C, hC, hmove⟩ := exists_ambientDenseMotionStage_threshold hP (leastSidePeriod P)
    (fun _ hR i => side_dvd_leastSidePeriod hR i)
  refine ⟨C, hC, ?_⟩
  intro M hM base a ha foreign carrierAnchor sizes axis occupied source height D low high start
  dsimp only
  intro hGeom hCa hExt hq hD hl hh hH hsrc hmax hFF htype
  let B := macroGridBox carrierAnchor a sizes
  let p := macroCellAnchor carrierAnchor a source
  let q := p + Pi.single axis (D : ℤ)
  let E := B.axisSlab axis (B.lower axis) (q axis + (a : ℤ))
  let H := low + high
  let dense := Boundary.macroSubset carrierAnchor a ha sizes occupied height
  let indices := occupied.map (macroCellIndex carrierAnchor a ha sizes).toEmbedding
  let k := macroCellIndex carrierAnchor a ha sizes source
  let S := regularBoxCell B a k
  have hSource : S = square a p := (macroCellBox_eq_regularCell carrierAnchor a ha sizes source).symm
  have hTarget : S.translate (Pi.single axis (D : ℤ)) = square a q := by
    rw [hSource]
    apply square_positive_translate a p q axis D
    · simp [q]
    · intro i hi
      simp [q, Pi.single_eq_of_ne hi]
  have hqS : q axis + (a : ℤ) = S.upper axis + (D : ℤ) := by
    rw [hSource]
    simp only [square, q, Pi.add_apply, Pi.single_eq_same]
    ring
  have hwidth : ∀ i, (a : ℤ) ≤ B.upper i - B.lower i := macroGrid_thick carrierAnchor a sizes
  have hq' : B.upper axis ≤ q axis := hq
  have hBsub : B.finsetCells ⊆ E.finsetCells := by
    intro u hu
    have hm := (B.mem_finsetCells_iff u).mp hu
    apply (B.mem_axisSlab_finsetCells axis (B.lower axis) (q axis + (a : ℤ)) u).mpr
    exact ⟨(hm axis).1, by have := (hm axis).2; omega, fun j _ => hm j⟩
  have hEsub : E.finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have hn : E.IsNestedIn base := hGeom.nested none (by simp [holeTags])
    have hi := (E.mem_finsetCells_iff u).mp hu i
    exact ⟨(hn i).1.trans hi.1, hi.2.trans_le (hn i).2.2⟩
  have hSsub : (square a p).finsetCells ⊆ E.finsetCells := by
    rw [← hSource]
    exact (regularBoxCell_subset B a ha hwidth k).trans hBsub
  have hQsub : (square a q).finsetCells ⊆ E.finsetCells := by
    intro u hu
    have hnest := regularBoxCell_nested B ha hwidth k
    change S.IsNestedIn B at hnest
    rw [hSource] at hnest
    have hu' := ((square a q).mem_finsetCells_iff u).mp hu
    apply (B.mem_axisSlab_finsetCells axis (B.lower axis) (q axis + (a : ℤ)) u).mpr
    have hi := hu' axis
    change q axis ≤ u axis ∧ u axis < q axis + (a : ℤ) at hi
    exact ⟨((hnest axis).1.trans ((hnest axis).2.1.trans ((hnest axis).2.2.trans hq'))).trans hi.1,
      hi.2, fun j hj => by
        have hj' : q j = p j := by simp [q, Pi.single_eq_of_ne hj]
        have h := hu' j
        change q j ≤ u j ∧ u j < q j + (a : ℤ) at h
        rw [hj'] at h
        exact ⟨(hnest j).1.trans h.1, h.2.trans_le (hnest j).2.2⟩⟩
  have hFE : Disjoint foreign.footprints E.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
    have hs : E.SeparatedBy (square a t) (6 * (C : ℤ)) :=
      hGeom.separated none (by simp [holeTags]) (some t) (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells (by positivity)) hv hut
  have hindices : dense.footprints = indices.biUnion fun k => (regularBoxCell B a k).finsetCells :=
    Boundary.macroSubset_regular_footprints _ _ _ _ _ _
  have hDenseSub : dense.footprints ⊆ B.finsetCells := by
    rw [hindices]
    intro u hu
    obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hu
    exact regularBoxCell_subset B a ha hwidth i hmem
  have hFD : Disjoint foreign.footprints dense.footprints := hFE.mono_right (hDenseSub.trans hBsub)
  let stable := foreign.append dense hFD
  have hStable : stable.Fits base.finsetCells H :=
    Boundary.fits_append ha hFD hFF
      (Boundary.macroSubset_fits _ _ _ _ _ _ _ _ (hBsub.trans hEsub) htype)
  have hOld : Disjoint dense.footprints (square a p).finsetCells := by
    rw [hindices, ← hSource]
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hi
    have hne : macroCellIndex carrierAnchor a ha sizes o ≠ k := by
      intro he
      have he' := (macroCellIndex carrierAnchor a ha sizes).injective he
      exact hsrc (he' ▸ ho)
    exact Finset.disjoint_left.mp
      (regularBoxCells_pairwiseDisjoint B a ha hwidth trivial trivial hne) hmem hu'
  have hNew : Disjoint dense.footprints (square a q).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    have hb := (B.mem_finsetCells_iff u).mp (hDenseSub hu) axis
    have hqmem := ((square a q).mem_finsetCells_iff u).mp hu' axis
    exact (not_lt_of_ge (hq'.trans hqmem.1)) hb.2
  have hStableCells : stable.footprints = foreign.footprints ∪
      indices.biUnion fun k => (regularBoxCell B a k).finsetCells := by
    rw [Boundary.footprints_append, hindices]
  have hdisP : Disjoint stable.footprints (square a p).finsetCells := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hFE.mono_right hSsub, hOld⟩
  have hdisQ : Disjoint stable.footprints (square a q).finsetCells := by
    rw [Boundary.footprints_append]
    exact Finset.disjoint_union_left.mpr ⟨hFE.mono_right hQsub, hNew⟩
  have hG' : StageGeometry C base foreign.anchors (square a)
      (B.axisSlab axis (B.lower axis) (S.upper axis + (D : ℤ))) := by
    rw [← hqS]
    exact hGeom
  have hExt' : (a : ℤ) ≤ S.upper axis + (D : ℤ) - B.upper axis := by
    rw [← hqS]
    exact hExt
  have hsrc' : k ∉ indices := by
    intro he
    obtain ⟨o, ho, hk⟩ := Finset.mem_map.mp he
    have h := (macroCellIndex carrierAnchor a ha sizes).injective hk
    exact hsrc (h ▸ ho)
  have hmax' : ∀ j ∈ indices, (∀ i ≠ axis, j i = k i) → (j axis).val ≤ (k axis).val := by
    intro j hj _
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hj
    change ((macroCellIndex carrierAnchor a ha sizes o) axis).val ≤
      ((macroCellIndex carrierAnchor a ha sizes source) axis).val
    simpa only [macroCellIndex_val] using hmax o ho
  have hPeriod := leastSidePeriod_dvd hM
  have hgeom := hmove base B foreign.anchors (square a) a k axis indices D low high start
    hG' hCa hwidth hExt' (hPeriod.trans hD) hl hh (hPeriod.trans hH) hsrc' hmax'
  change FiniteRegionTiling P (region base.finsetCells
      (foreign.footprints ∪ indices.biUnion fun j => (regularBoxCell B a j).finsetCells)
      S.finsetCells (S.translate (Pi.single axis (D : ℤ))).finsetCells start H low high) ∧
    FiniteRegionTiling P (region base.finsetCells
      (foreign.footprints ∪ indices.biUnion fun j => (regularBoxCell B a j).finsetCells)
      (S.translate (Pi.single axis (D : ℤ))).finsetCells S.finsetCells start H low high) at hgeom
  rw [hTarget, hSource, ← hStableCells] at hgeom
  have hfwd := certify_single_particle_motion ha base stable p q start (le_rfl : low + high ≤ H)
    hStable (hSsub.trans hEsub) (hQsub.trans hEsub) hdisP hdisQ hgeom.1
  have hrev := certify_single_particle_motion ha base stable q p start (le_rfl : low + high ≤ H)
    hStable (hQsub.trans hEsub) (hSsub.trans hEsub) hdisQ hdisP hgeom.2
  have he : low + high - high = low := by omega
  simp only [he] at hfwd hrev
  obtain ⟨hp1, hq1, hfp, hfq, hfd, hft⟩ := hfwd
  obtain ⟨hq2, hp2, hrq, hrp, hrd, hrt⟩ := hrev
  exact ⟨hFD, hp1, hq1, ⟨hfp, hfq, by simp, hfd, by simp, hft⟩,
    ⟨hrq, hrp, by simp, hrd, by simp, hrt⟩⟩

end ContinuousRectangleTilings.ParticleBoundaryStages


