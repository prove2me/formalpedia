-- Prove2me | Definitions.hex_30.hex_5d.Def_RectangleTilingsMultiDenseContextMovies
-- name    : RectangleTilingsMultiDenseContextMovies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:40.67309+00:00
-- url     : https://prove2.me/theorems/305d06e2-35fe-5af7-9d53-17d270510002
-- title:
--   RectangleTilingsMultiDenseContextMovies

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_ad.hex_79.Def_RectangleTilingsUniformDenseTransfer
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_61.hex_35.Def_RectangleTilingsMultipleWaitingCarriers
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_ab.hex_04.Def_RectangleTilingsDenseIdle
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge

/-! Extend a local movie while actual dense carriers wait outside its workspace. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseContextMovies
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open scoped Classical

theorem prism_biUnion {ι : Type*} (start : ℤ) (H : ℕ) (I : Finset ι) (F : ι → Finset (Site 2)) :
    tailPrismCells start H (I.biUnion F) = I.biUnion (fun i => tailPrismCells start H (F i)) := by
  ext u
  simp only [mem_tailPrismCells, Finset.mem_biUnion]
  constructor
  · rintro ⟨hl, hh, i, hi, hu⟩
    exact ⟨i, hi, hl, hh, hu⟩
  · rintro ⟨i, hi, hl, hh, hu⟩
    exact ⟨hl, hh, i, hi, hu⟩

theorem prism_disjoint {A B : Finset (Site 2)} (hd : Disjoint A B) (start : ℤ) (H : ℕ) :
    Disjoint (tailPrismCells start H A) (tailPrismCells start H B) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp hd ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    ((mem_tailPrismCells _ _ _ u).mp hv).2.2

theorem prism_subset {A B : Finset (Site 2)} (h : A ⊆ B) (start : ℤ) (H : ℕ) :
    tailPrismCells start H A ⊆ tailPrismCells start H B := by
  intro u hu
  obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, h hv⟩

/-- Assemble a finite disjoint family without separating anchors inside
an individual dense packet. All literal occupied heights are retained. -/
theorem exists_boundary_family {ι : Type*} (a : ℕ) (ha : 0 < a) (I : Finset ι)
    (packet : ι → Boundary a)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => (packet i).footprints)) :
    ∃ S : Boundary a,
      S.anchors = I.biUnion (fun i => (packet i).anchors) ∧
      S.footprints = I.biUnion (fun i => (packet i).footprints) ∧
      (∀ i ∈ I, ∀ u ∈ (packet i).anchors, S.height u = (packet i).height u) ∧
      (∀ start, S.prefix start = I.biUnion (fun i => (packet i).prefix start)) ∧
      (∀ start H, S.tail start H = I.biUnion (fun i => (packet i).tail start H)) ∧
      ∀ M : ℕ+, S.inventory M = ∑ i ∈ I, (packet i).inventory M := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨Boundary.empty a, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Boundary.empty]
    · simp [Boundary.empty_footprints]
    · simp
    · simp [Boundary.empty_prefix]
    · simp [Boundary.empty_tail]
    · intro M; simp [Boundary.inventory, Boundary.empty, placedInventory]
  | @insert i I hi ih =>
    have hmem : ∀ j ∈ I, j ∈ insert i I := fun j hj => Finset.mem_insert_of_mem hj
    obtain ⟨T, hTa, hTf, hTh, hTp, hTt, hTi⟩ := ih
      (fun j hj k hk hne => hd (hmem j hj) (hmem k hk) hne)
    have hc : Disjoint (packet i).footprints T.footprints := by
      rw [hTf]
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp
        (hd (Finset.mem_insert_self i I) (hmem j hj) (fun he => hi (he.symm ▸ hj))) hu hv
    refine ⟨(packet i).append T hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (packet i).anchors ∪ T.anchors = _
      rw [Finset.biUnion_insert, hTa]
    · rw [Boundary.footprints_append, hTf, Finset.biUnion_insert]
    · intro j hj u hu
      by_cases he : j = i
      · subst j
        change (if u ∈ (packet i).anchors then (packet i).height u else T.height u) = _
        rw [if_pos hu]
      · have hj' : j ∈ I := (Finset.mem_insert.mp hj).resolve_left he
        have huT : u ∈ T.anchors := by rw [hTa]; exact Finset.mem_biUnion.mpr ⟨j, hj', hu⟩
        have huNot : u ∉ (packet i).anchors := fun h =>
          Finset.disjoint_left.mp ((packet i).anchor_disjoint T ha hc) h huT
        change (if u ∈ (packet i).anchors then (packet i).height u else T.height u) = _
        rw [if_neg huNot]
        exact hTh j hj' u hu
    · intro start
      rw [Boundary.prefix_append _ _ ha, hTp, Finset.biUnion_insert]
    · intro start H
      rw [Boundary.tail_append _ _ ha, hTt, Finset.biUnion_insert]
    · intro M
      rw [Boundary.append_inventory _ _ ha M, hTi, Finset.sum_insert hi]

/-- Arbitrary dense occupied sets may wait throughout a local movie.
Only their whole carriers need ambient separation; the individual
waiting square anchors need no sparse separation hypothesis. -/
theorem exists_extend_local_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {ι : Type} (base work : HalfOpenLatticeBox 2) (I : Finset ι)
      (carrier : ι → HalfOpenLatticeBox 2) (kept : ι → Finset (Site 2))
      (a : ℕ) (ha : 0 < a) (waiting input output : Boundary a)
      (extra : Finset (Site 3)) (start : ℤ) (H : ℕ),
      StageGeometry C base I carrier work →
      (∀ j, (C : ℤ) ≤ work.upper j - work.lower j) →
      (∀ i ∈ I, kept i ⊆ (carrier i).finsetCells) →
      waiting.footprints = I.biUnion kept →
      (∀ u ∈ waiting.anchors, waiting.height u ≤ H) → M ∣ H →
      (∀ i ∈ I, FiniteRegionTiling P (tailPrismCells start H ((carrier i).finsetCells \ kept i))) →
      PositiveBoundaryStage P work.finsetCells input output extra start H →
      ∃ hwi : Disjoint waiting.footprints input.footprints,
        ∃ hwo : Disjoint waiting.footprints output.footprints,
          PositiveBoundaryStage P base.finsetCells (waiting.append input hwi)
            (waiting.append output hwo) extra start H := by
  obtain ⟨C, hC, hbackground⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  refine ⟨C, hC, ?_⟩
  intro M hM ι base work I carrier kept a ha waiting input output extra start H G hwork hkeep hfoot hheight hMH hidle hlocal
  let tags := holeTags I
  let box := taggedHole work carrier
  let whole := tailPrismCells start H base.finsetCells
  let activeReserve := extra ∪ (input.prefix start ∪ output.tail start H)
  let large : Option ι → Finset (Site 3) := fun tag => tailPrismCells start H (box tag).finsetCells
  let small : Option ι → Finset (Site 3) := fun tag =>
    tag.elim activeReserve (fun i => tailPrismCells start H (kept i))
  have hboxSub (tag : Option ι) (ht : tag ∈ tags) : (box tag).finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro j
    have hn := G.nested tag ht j
    have hm := ((box tag).mem_finsetCells_iff u).mp hu j
    exact ⟨hn.1.trans hm.1, hm.2.trans_le hn.2.2⟩
  have hworkSub : work.finsetCells ⊆ base.finsetCells := hboxSub none (by simp [tags, holeTags])
  have hwaitWork : Disjoint waiting.footprints work.finsetCells := by
    rw [hfoot]
    apply Finset.disjoint_left.mpr
    intro u hu hw
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    have hs := G.separated (some i) (by simpa [tags, holeTags] using hi) none (by simp [tags, holeTags]) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells (by positivity)) (hkeep i hi hu) hw
  have hinputWork : input.footprints ⊆ work.finsetCells := footprints_subset hlocal.inputFits
  have houtputWork : output.footprints ⊆ work.finsetCells := footprints_subset hlocal.outputFits
  have hwi : Disjoint waiting.footprints input.footprints := hwaitWork.mono_right hinputWork
  have hwo : Disjoint waiting.footprints output.footprints := hwaitWork.mono_right houtputWork
  have hwaitFit : waiting.Fits base.finsetCells H := by
    intro u hu
    refine ⟨hheight u hu, ?_⟩
    intro v hv
    have hmem : v ∈ waiting.footprints := Finset.mem_biUnion.mpr ⟨u, hu, hv⟩
    rw [hfoot] at hmem
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hmem
    exact hboxSub (some i) (by simpa [tags, holeTags] using hi) (hkeep i hi hv)
  have hactiveSub : activeReserve ⊆ tailPrismCells start H work.finsetCells :=
    Finset.union_subset hlocal.extraSubset
      (Finset.union_subset (input.prefix_subset hlocal.inputFits start) (output.tail_subset hlocal.outputFits start))
  have hbackground' := hbackground M hM base tags box G.baseThick G.nested
    (fun tag ht j => by
      cases tag with
      | none => exact hwork j
      | some i => exact G.stationaryThick i (by simpa [tags, holeTags] using ht) j)
    G.lowerGap G.upperGap G.separated start H hMH
  have hout : FiniteRegionTiling P (whole \ (∅ ∪ tags.biUnion large)) := by
    rw [Finset.empty_union]
    dsimp only [whole, large]
    rw [← prism_biUnion, ← tailPrismCells_sdiff]
    exact hbackground'
  have hinside (tag : Option ι) (ht : tag ∈ tags) : FiniteRegionTiling P (large tag \ small tag) := by
    cases tag with
    | none => exact hlocal.tile
    | some i =>
      have hi : i ∈ I := by simpa [tags, holeTags] using ht
      dsimp only [large, small, box, taggedHole, Option.elim_some]
      rw [← tailPrismCells_sdiff]
      exact hidle i hi
  have hfilled := finiteRegionTiling_fill_waiting_carriers whole ∅ tags large small
    (fun tag ht => prism_subset (hboxSub tag ht) start H)
    (fun tag ht => by
      cases tag with
      | none => exact hactiveSub
      | some i => exact prism_subset (hkeep i (by simpa [tags, holeTags] using ht)) start H)
    (by
      intro tag ht other ho hne
      exact prism_disjoint ((G.separated tag ht other ho hne).disjoint_finsetCells (by positivity)) start H)
    (by intro tag _; simp) hout hinside
  have hsmall : tags.biUnion small = activeReserve ∪ tailPrismCells start H waiting.footprints := by
    rw [hfoot, prism_biUnion]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨tag, ht, hu⟩
      cases tag with
      | none => exact Or.inl hu
      | some i => exact Or.inr ⟨i, by simpa [tags, holeTags] using ht, hu⟩
    · rintro (hu | ⟨i, hi, hu⟩)
      · exact ⟨none, by simp [tags, holeTags], hu⟩
      · exact ⟨some i, by simpa [tags, holeTags] using hi, hu⟩
  rw [Finset.empty_union, hsmall] at hfilled
  have hwaitPrismWork := prism_disjoint hwaitWork start H
  have hwaitReserve := waiting.reserves_of_stationary start H hheight
  have hwaitPrefix : waiting.prefix start ⊆ tailPrismCells start H waiting.footprints := by
    rw [← hwaitReserve]
    exact Finset.subset_union_left
  have hwaitTail : waiting.tail start H ⊆ tailPrismCells start H waiting.footprints := by
    rw [← hwaitReserve]
    exact Finset.subset_union_right
  have hprefix := input.prefix_subset hlocal.inputFits start
  have htail := output.tail_subset hlocal.outputFits start
  refine ⟨hwi, hwo, Boundary.fits_append ha hwi hwaitFit
      (fun u hu => ⟨(hlocal.inputFits u hu).1, ((hlocal.inputFits u hu).2).trans hworkSub⟩),
    Boundary.fits_append ha hwo hwaitFit
      (fun u hu => ⟨(hlocal.outputFits u hu).1, ((hlocal.outputFits u hu).2).trans hworkSub⟩),
    hlocal.extraSubset.trans (prism_subset hworkSub start H), ?_, ?_, ?_⟩
  · rw [Boundary.prefix_append _ _ ha, Boundary.tail_append _ _ ha]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨waiting.prefix_tail_disjoint start H, hwaitPrismWork.mono hwaitPrefix htail⟩,
        Finset.disjoint_union_right.mpr ⟨hwaitPrismWork.symm.mono hprefix hwaitTail, hlocal.reservesDisjoint⟩⟩
  · rw [Boundary.prefix_append _ _ ha, Boundary.tail_append _ _ ha]
    have hw : Disjoint extra (waiting.prefix start ∪ waiting.tail start H) := by
      rw [hwaitReserve]
      exact hwaitPrismWork.symm.mono_left hlocal.extraSubset
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.disjoint_left.mp hw hu (Finset.mem_union_left _ hv)
      · exact Finset.disjoint_left.mp hlocal.extrasDisjoint hu (Finset.mem_union_left _ hv)
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.disjoint_left.mp hw hu (Finset.mem_union_right _ hv)
      · exact Finset.disjoint_left.mp hlocal.extrasDisjoint hu (Finset.mem_union_right _ hv)
  · have heq : extra ∪ ((waiting.prefix start ∪ input.prefix start) ∪
        (waiting.tail start H ∪ output.tail start H)) =
        activeReserve ∪ tailPrismCells start H waiting.footprints := by
      rw [← hwaitReserve]
      dsimp only [activeReserve]
      ext u
      simp only [Finset.mem_union]
      tauto
    simpa only [stageRegion, Boundary.prefix_append _ _ ha, Boundary.tail_append _ _ ha, heq] using hfilled

/-- All waiting interiors in the preceding extension are constructed
from the original palette, for arbitrary finite occupied macro grids. -/
theorem exists_extend_macro_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {ι : Type} (base work : HalfOpenLatticeBox 2) (I : Finset ι)
      (origin : ι → Site 2) (sizes : ι → Box 2) (occupied : ∀ i, Finset (Offset (sizes i)))
      (a : ℕ) (ha : 0 < a) (waiting input output : Boundary a)
      (extra : Finset (Site 3)) (start : ℤ) (H : ℕ),
      StageGeometry C base I (fun i => macroGridBox (origin i) a (sizes i)) work →
      (∀ j, (C : ℤ) ≤ work.upper j - work.lower j) → C ≤ a →
      waiting.footprints = I.biUnion (fun i => (occupied i).biUnion
        (fun o => (macroCellBox (origin i) a o).finsetCells)) →
      (∀ u ∈ waiting.anchors, waiting.height u ≤ H) → M ∣ H →
      PositiveBoundaryStage P work.finsetCells input output extra start H →
      ∃ hwi : Disjoint waiting.footprints input.footprints,
        ∃ hwo : Disjoint waiting.footprints output.footprints,
          PositiveBoundaryStage P base.finsetCells (waiting.append input hwi)
            (waiting.append output hwo) extra start H := by
  obtain ⟨Cb, hCb, hextend⟩ := exists_extend_local_stage_uniform_threshold hP
  obtain ⟨Ci, _, hidle⟩ := exists_denseIdle_threshold hP (leastSidePeriod P)
    (fun _ hR => side_dvd_leastSidePeriod hR 0)
  let C := max Cb Ci
  have hb : Cb ≤ C := Nat.le_max_left _ _
  have hi : Ci ≤ C := Nat.le_max_right _ _
  refine ⟨C, hCb.trans_le hb, ?_⟩
  intro M hM ι base work I origin sizes occupied a ha waiting input output extra start H G hwork hCa hfoot hheight hMH hlocal
  let kept : ι → Finset (Site 2) := fun i =>
    (Boundary.macroSubset (origin i) a ha (sizes i) (occupied i) (fun _ => 0)).footprints
  have hkeep (i : ι) (_hi : i ∈ I) : kept i ⊆ (macroGridBox (origin i) a (sizes i)).finsetCells :=
    footprints_subset (Boundary.macroSubset_fits (origin i) a ha (sizes i) (occupied i)
      (fun _ => 0) _ 0 Finset.Subset.rfl (fun _ _ => le_rfl))
  have hfoot' : waiting.footprints = I.biUnion kept := by
    simpa only [kept, Boundary.macroSubset_footprints] using hfoot
  have hinside (i : ι) (_hi : i ∈ I) :
      FiniteRegionTiling P (tailPrismCells start H ((macroGridBox (origin i) a (sizes i)).finsetCells \ kept i)) := by
    have ht := hidle (macroGridBox (origin i) a (sizes i)) a
      ((occupied i).map (macroCellIndex (origin i) a ha (sizes i)).toEmbedding) start H
      (hi.trans hCa) (macroGrid_thick (origin i) a (sizes i)) ((leastSidePeriod_dvd hM).trans hMH)
    rwa [← Boundary.macroSubset_regular_footprints (origin i) a ha (sizes i) (occupied i) (fun _ => 0)] at ht
  exact hextend M hM base work I (fun i => macroGridBox (origin i) a (sizes i)) kept a ha
    waiting input output extra start H (G.mono hb)
    (fun j => (show (Cb : ℤ) ≤ C by exact_mod_cast hb).trans (hwork j))
    hkeep hfoot' hheight hMH hinside hlocal

/-- A complete actual gather/disperse movie extends to the ambient box
with every other dense packet fixed. Its duration and period are unchanged. -/
theorem exists_extend_macro_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {ι : Type} (base work : HalfOpenLatticeBox 2) (I : Finset ι)
      (origin : ι → Site 2) (sizes : ι → Box 2) (occupied : ∀ i, Finset (Offset (sizes i)))
      (a : ℕ) (ha : 0 < a) (waiting : Boundary a)
      (T : RealizedParticleReplacement.BoundaryTransfer P M (a := a) work.finsetCells),
      StageGeometry C base I (fun i => macroGridBox (origin i) a (sizes i)) work →
      (∀ j, (C : ℤ) ≤ work.upper j - work.lower j) → C ≤ a →
      waiting.footprints = I.biUnion (fun i => (occupied i).biUnion
        (fun o => (macroCellBox (origin i) a o).finsetCells)) →
      (∀ u ∈ waiting.anchors, waiting.height u ≤ T.duration) →
      ∃ hwd : Disjoint waiting.footprints T.dense.footprints,
        ∃ hws : Disjoint waiting.footprints T.sparse.footprints,
          ∃ U : RealizedParticleReplacement.BoundaryTransfer P M (a := a) base.finsetCells,
            U.dense = waiting.append T.dense hwd ∧
            U.sparse = waiting.append T.sparse hws ∧ U.duration = T.duration := by
  obtain ⟨C, hC, hextend⟩ := exists_extend_macro_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι base work I origin sizes occupied a ha waiting T G hwork hCa hfoot hheight
  obtain ⟨d, hd, _⟩ := T.disperse 0
  obtain ⟨hwd, _, _⟩ := hextend (M : ℕ) hM base work I origin sizes occupied a ha waiting T.dense d ∅
    0 T.duration G hwork hCa hfoot hheight T.period hd
  obtain ⟨s, hs, _⟩ := T.gather 0
  obtain ⟨hws, _, _⟩ := hextend (M : ℕ) hM base work I origin sizes occupied a ha waiting T.sparse s ∅
    0 T.duration G hwork hCa hfoot hheight T.period hs
  let U : RealizedParticleReplacement.BoundaryTransfer P M (a := a) base.finsetCells :=
    { dense := waiting.append T.dense hwd
      sparse := waiting.append T.sparse hws
      duration := T.duration
      period := T.period
      gather := by
        intro start
        obtain ⟨v, hv, hp⟩ := T.gather start
        obtain ⟨_, hwv, hglobal⟩ := hextend (M : ℕ) hM base work I origin sizes occupied a ha waiting T.sparse v ∅
          start T.duration G hwork hCa hfoot hheight T.period hv
        exact ⟨waiting.append v hwv, hglobal, RealizedParticleReplacement.phase_append_right waiting hp hwv hwd⟩
      disperse := by
        intro start
        obtain ⟨v, hv, hp⟩ := T.disperse start
        obtain ⟨_, hwv, hglobal⟩ := hextend (M : ℕ) hM base work I origin sizes occupied a ha waiting T.dense v ∅
          start T.duration G hwork hCa hfoot hheight T.period hv
        exact ⟨waiting.append v hwv, hglobal, RealizedParticleReplacement.phase_append_right waiting hp hwv hws⟩
      inventory := by
        rw [Boundary.append_inventory waiting T.dense ha M hwd,
          Boundary.append_inventory waiting T.sparse ha M hws, T.inventory] }
  exact ⟨hwd, hws, U, rfl, rfl, rfl⟩



end ContinuousRectangleTilings.MultiDenseContextMovies


