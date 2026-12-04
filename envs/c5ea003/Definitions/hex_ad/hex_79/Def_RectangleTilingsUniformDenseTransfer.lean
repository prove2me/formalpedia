-- Prove2me | Definitions.hex_ad.hex_79.Def_RectangleTilingsUniformDenseTransfer
-- name    : RectangleTilingsUniformDenseTransfer
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:06.455485+00:00
-- url     : https://prove2.me/theorems/ad79425b-f0b8-567d-b3b8-326ab8a1d8e2
-- title:
--   RectangleTilingsUniformDenseTransfer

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
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_63.hex_e4.Def_RectangleTilingsProtectedDenseTransport
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries

/-! Palette-only dense-transfer cutoffs, uniform over every finite packet shape. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.DenseContextMovies
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan DenseDispersalStages
open scoped Classical

theorem exists_context_step_all_shapes_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) →
      ∀ (start : ℤ) (t : Fin occupied.card), ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height t.val) U ∅ start (6 * H) ∧
        PhaseMatched (M : ℕ) U (wholePose G ha height (t.val + 1)) ∧
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height (t.val + 1)) V ∅ start (6 * H) ∧
        PhaseMatched (M : ℕ) V (wholePose G ha height t.val) := by
  obtain ⟨C, hC, hmove⟩ := exists_protected_macro_parking_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied axis p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed start t
  let foreign := foreignPrefix G ha height t.val
  let I := remaining E (t.val + 1)
  let source := E.offset t
  let low := height source
  let high := H - low
  have hsrc := selected_extreme E t
  have hlh := hh source (E.enumeration t).property
  have hsum : low + high = H := by dsimp [low, high]; omega
  have hlow : C ≤ low := G.moving.period.trans hlh.1
  have hhigh : C ≤ high := by dsimp [high]; have := G.moving.period; omega
  have hfitFixed : fixed.Fits base.finsetCells H :=
    fun u hu => ⟨hfixed u hu, square_subset_of_margin (G.fixedMargin u hu)⟩
  have hfitPark : (parkedBoundary E K ha height t.val).Fits base.finsetCells H := by
    apply Boundary.ofIndexed_fits
    intro i _
    exact ⟨by have := hh (E.offset i) (E.enumeration i).property; omega,
      square_subset_of_margin (G.moving.parkedMargin i)⟩
  have hforeign : foreign.Fits base.finsetCells H :=
    Boundary.fits_append ha (G.fixed_disjoint_parkedBoundary ha height t.val) hfitFixed hfitPark
  have hcount : (holeTags foreign.anchors).card ≤ N := by
    have hcardPark : (parkedBoundary E K ha height t.val).anchors.card ≤ occupied.card := by
      change ((parkedIndices occupied t.val).map _).card ≤ occupied.card
      rw [Finset.card_map, parkedIndices_card _ (by omega)]
      exact t.isLt.le
    have hcard : foreign.anchors.card ≤ fixed.anchors.card + occupied.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hcardPark _)
    simpa only [holeTags, Finset.card_cons, Finset.card_map] using
      (show foreign.anchors.card + 1 ≤ N by have := G.count; omega)
  have hprotected (u : Site 2) (hu : u ∈ foreign.anchors) :
      (denseOutwardWorkspace (macroGridBox p a sizes) axis a S (M : ℕ)).SeparatedBy (square a u) (S : ℤ) := by
    rcases Finset.mem_union.mp hu with hu | hu
    · exact G.workspaceFixed u hu
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      exact G.moving.workspaceClear i
  have hparkclear (tag : Option (Site 2)) (htag : tag ∈ holeTags foreign.anchors) :
      (square a (K.anchor t)).SeparatedBy (taggedHole (macroGridBox p a sizes) (square a) tag) (S : ℤ) := by
    cases tag with
    | none => exact K.clearCarrier t
    | some u =>
      have hu : u ∈ foreign.anchors := by simpa [holeTags] using htag
      rcases Finset.mem_union.mp hu with hu | hu
      · exact G.parkingSeparated t u hu
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        have hit := (Finset.mem_filter.mp hi).2
        exact K.separated t i (fun he => by subst i; omega)
  obtain ⟨hf, hi, ho, hforward, hreverse⟩ := hmove (M : ℕ) hM base a ha foreign p sizes axis I source height
    g S N B₀ low high start (K.anchor t) G.moving.period G.moving.squareSize hlow hhigh
    (by simpa only [hsum] using hMH) G.moving.gap G.moving.gap_le G.moving.isolation
    (G.foreign_geometry ha height M.pos t.val) G.moving.workspaceOut
    (fun j _ => G.moving.carrierMargin j) hprotected hsrc.2.1 hsrc.2.2
    (by simpa only [hsum] using hforeign)
    (fun o ho => by have := hh o (remaining_subset E _ ho); omega) hcount G.moving.sideBound G.moving.carrierWidth
    (G.moving.parkedMargin t) (fun j => (K.residue t j).symm) G.moving.room hparkclear
  have htotal : H + 5 * H = 6 * H := by omega
  have htotal' : 5 * H + H = 6 * H := by omega
  simp only [hsum, htotal, htotal'] at hforward hreverse
  let context := foreign.append (Boundary.macroSubset p a ha sizes I height) hf
  have hcontext : context.Agrees (fixed.append (stable E K ha height t) (G.fixed_disjoint_stable ha height t)) :=
    G.context_agrees ha height t hf
  obtain ⟨hOld, hNew, hbefore, hafter⟩ := step_context_agrees E K ha height t
  have hFOld : Disjoint fixed.footprints (Boundary.single a (denseAnchor E p a t) low).footprints := by
    rw [Boundary.single_footprints]
    exact G.fixed_disjoint_carrier.mono_right (dense_square_subset_carrier E p a ha t)
  have hFNew : Disjoint fixed.footprints (Boundary.single a (K.anchor t) low).footprints := by
    rw [Boundary.single_footprints]
    exact G.fixed_disjoint_parking t
  have hbefore' : (context.append (Boundary.single a (denseAnchor E p a t) low) hi).Agrees
      (wholePose G ha height t.val) :=
    external_single_pose_agrees fixed (stable E K ha height t) context _ _ hOld hi
      (G.fixed_disjoint_stable ha height t) hFOld (G.fixed_disjoint_pose ha height t.val) hcontext hbefore
  have hafter' : (context.append (Boundary.single a (K.anchor t) low) ho).Agrees
      (wholePose G ha height (t.val + 1)) :=
    external_single_pose_agrees fixed (stable E K ha height t) context (Boundary.single a (K.anchor t) low) _ hNew ho
      (G.fixed_disjoint_stable ha height t) hFNew (G.fixed_disjoint_pose ha height (t.val + 1)) hcontext hafter
  have hemit : 5 * H - high = 4 * H + low := by dsimp [high]; omega
  have hmod : Nat.ModEq (M : ℕ) (5 * H - high) low := by
    rw [hemit]
    have hd : Nat.ModEq (M : ℕ) (4 * H) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hMH 4)
    simpa only [zero_add] using hd.add (Nat.ModEq.refl low)
  let U := (context.append (Boundary.single a (K.anchor t) (5 * H - high)) ho).shiftHeight H
  let V := (context.append (Boundary.single a (denseAnchor E p a t) low) hi).shiftHeight (5 * H)
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hforward hbefore' ⟨rfl, fun _ _ => rfl⟩
  · exact ((phase_append_single (b := 5 * H - high) (c := low) context (K.anchor t) ho ho hmod).shiftHeight_left hMH).trans
      (hafter'.phaseMatched _)
  · exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hreverse hafter' ⟨rfl, fun _ _ => rfl⟩
  · exact (hbefore'.phaseMatched _).shiftHeight_left (dvd_mul_of_dvd_right hMH 5)

theorem exists_context_movies_all_shapes_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height 0) U ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) U (wholePose G ha height occupied.card) ∧
        PositiveBoundaryStage P base.finsetCells (wholePose G ha height occupied.card) V ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) V (wholePose G ha height 0) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_context_step_all_shapes_uniform_threshold hP
  obtain ⟨Cj, hjoin⟩ := exists_rebased_movie_uniform_threshold hP
  refine ⟨max Cm Cj, hCm.trans_le (Nat.le_max_left _ _), ?_⟩
  intro M hM sizes occupied axis p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  have Gm := G.mono (Nat.le_max_left Cm Cj)
  have hja : Cj ≤ a := (Nat.le_max_right _ _).trans G.moving.squareSize
  have hf (j : ℕ) (hj : j < occupied.card) : ∃ U : Boundary a,
      PositiveBoundaryStage P base.finsetCells (wholePose G ha height j) U ∅
        (start + ((j * (6 * H) : ℕ) : ℤ)) (6 * H) ∧
      PhaseMatched (M : ℕ) U (wholePose G ha height (j + 1)) := by
    obtain ⟨U, V, hstage, hphase, _, _⟩ := hmove M hM E K ha fixed height base g N B₀ Gm H hMH h4H hh hfixed
      (start + ((j * (6 * H) : ℕ) : ℤ)) ⟨j, hj⟩
    exact ⟨U, hstage, hphase⟩
  have hr (j : ℕ) (hj : j < occupied.card) : ∃ V : Boundary a,
      PositiveBoundaryStage P base.finsetCells (wholePose G ha height (occupied.card - j)) V ∅
        (start + ((j * (6 * H) : ℕ) : ℤ)) (6 * H) ∧
      PhaseMatched (M : ℕ) V (wholePose G ha height (occupied.card - (j + 1))) := by
    let s := reverseIndex occupied ⟨j, hj⟩
    obtain ⟨U, V, _, _, hstage, hphase⟩ := hmove M hM E K ha fixed height base g N B₀ Gm H hMH h4H hh hfixed
      (start + ((j * (6 * H) : ℕ) : ℤ)) s
    have hs : s.val + 1 = occupied.card - j := by dsimp [s, reverseIndex]; omega
    exact ⟨V, hs ▸ hstage, hphase⟩
  obtain ⟨U, hU, hpU⟩ := hjoin (M : ℕ) hM a base.finsetCells start (6 * H)
    (fun j => wholePose G ha height j) occupied.card hja (dvd_mul_of_dvd_right hMH 6) hn hf
  obtain ⟨V, hV, hpV⟩ := hjoin (M : ℕ) hM a base.finsetCells start (6 * H)
    (fun j => wholePose G ha height (occupied.card - j)) occupied.card hja (dvd_mul_of_dvd_right hMH 6) hn hr
  exact ⟨U, V, hU, hpU, by simpa only [Nat.sub_zero] using hV, by simpa only [Nat.sub_self] using hpV⟩

theorem exists_dense_context_movies_all_shapes_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∀ start : ℤ, ∃ U V : Boundary a,
        PositiveBoundaryStage P base.finsetCells (denseBoundary G ha height) U ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) U (sparseBoundary G ha height) ∧
        PositiveBoundaryStage P base.finsetCells (sparseBoundary G ha height) V ∅ start (occupied.card * (6 * H)) ∧
        PhaseMatched (M : ℕ) V (denseBoundary G ha height) := by
  obtain ⟨C, hC, hmovie⟩ := exists_context_movies_all_shapes_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied axis p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  obtain ⟨U, V, hU, hpU, hV, hpV⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
  exact ⟨U, V, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU (wholePose_start_agrees G ha height) ⟨rfl, fun _ _ => rfl⟩,
    hpU.trans ((wholePose_finish_agrees G ha height).phaseMatched _),
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hV (wholePose_finish_agrees G ha height) ⟨rfl, fun _ _ => rfl⟩,
    hpV.trans ((wholePose_start_agrees G ha height).phaseMatched _)⟩

end ContinuousRectangleTilings.DenseContextMovies

namespace ContinuousRectangleTilings.RealizedParticleReplacement
open TypedParticle ParticleBoundaryStages DenseDispersalPlan DenseDispersalStages
open scoped Classical

theorem exists_dense_context_transfer_all_shapes_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2} {p : Site 2} {a S : ℕ} (E : PeelingOrder occupied axis)
        (K : ParkedTargets E p a (M : ℕ) S) (ha : 0 < a) (fixed : Boundary a)
        (height : Offset sizes → ℕ) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ)
        (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (H : ℕ),
      (M : ℕ) ∣ H → 4 * (M : ℕ) ≤ H →
      (∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ)) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ H) → 0 < occupied.card →
      ∃ T : BoundaryTransfer P M (a := a) base.finsetCells,
        T.dense = DenseContextMovies.denseBoundary G ha height ∧
        T.sparse = DenseContextMovies.sparseBoundary G ha height ∧ T.duration = occupied.card * (6 * H) := by
  obtain ⟨C, hC, hmovie⟩ := DenseContextMovies.exists_dense_context_movies_all_shapes_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes occupied axis p a S E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn
  have hd := DenseContextMovies.wholePose_start_agrees G ha height
  have hs := DenseContextMovies.wholePose_finish_agrees G ha height
  have hinv : (DenseContextMovies.denseBoundary G ha height).inventory M =
      (DenseContextMovies.sparseBoundary G ha height).inventory M :=
    (agrees_inventory_eq M hd).symm.trans
      ((DenseContextMovies.wholePose_inventory_preserved M G ha height 0 occupied.card).trans
        (agrees_inventory_eq M hs))
  let T : BoundaryTransfer P M (a := a) base.finsetCells :=
    { dense := DenseContextMovies.denseBoundary G ha height
      sparse := DenseContextMovies.sparseBoundary G ha height
      duration := occupied.card * (6 * H)
      period := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hMH 6) occupied.card
      gather := by
        intro start
        obtain ⟨U, V, _, _, hV, hpV⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
        exact ⟨V, hV, hpV⟩
      disperse := by
        intro start
        obtain ⟨U, V, hU, hpU, _, _⟩ := hmovie M hM E K ha fixed height base g N B₀ G H hMH h4H hh hfixed hn start
        exact ⟨U, hU, hpU⟩
      inventory := hinv }
  exact ⟨T, rfl, rfl, rfl⟩

end ContinuousRectangleTilings.RealizedParticleReplacement


