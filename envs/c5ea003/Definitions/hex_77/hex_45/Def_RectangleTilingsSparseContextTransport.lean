-- Prove2me | Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
-- name    : RectangleTilingsSparseContextTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:40:31.103393+00:00
-- url     : https://prove2.me/theorems/7745f3dd-f1ce-5812-b85e-3a4f7a15980d
-- title:
--   RectangleTilingsSparseContextTransport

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
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_96.hex_96.Def_RectangleTilingsParticleMatching
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! # Sparse transport keeping an actual supplied context fixed -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.SparseContextTransport

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages ParticleTransportPlan ParticleTransportStages
open scoped Classical

variable {n : ℕ}

structure Geometry (C a : ℕ) (p q : Fin n → Site 2) (fixed : Boundary a)
    (base : HalfOpenLatticeBox 2) (M S g Q P : ℕ) : Prop where
  period : C ≤ M
  side : C ≤ a
  gap : 6 * C ≤ g
  gap_le : g ≤ S
  isolation : isolation (Q + P) M a a g ≤ (S : ℤ)
  fixedCount : fixed.anchors.card ≤ Q
  activeCount : n ≤ P
  sourceSeparated : Separated a S p
  targetSeparated : Separated a S q
  sourceClear : ClearOf a S p fixed.anchors (square a)
  targetClear : ClearOf a S q fixed.anchors (square a)
  sourceMargin : ∀ i, BoundaryMargin a g base (p i)
  targetMargin : ∀ i, BoundaryMargin a g base (q i)
  sourcePhase : ∀ i j, Int.ModEq (M : ℤ) (p i j) (q i j)
  fixedSeparated : ∀ u ∈ fixed.anchors, ∀ v ∈ fixed.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)
  fixedMargin : ∀ u ∈ fixed.anchors, BoundaryMargin a g base u
  fixedHeight : ∀ u ∈ fixed.anchors, fixed.height u ≤ 20 * M
  room : ∀ j, 2 * reach (Q + P) M a a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper j - base.lower j

theorem Geometry.mono {C D a M S g Q P : ℕ} {p q : Fin n → Site 2} {fixed : Boundary a}
    {base : HalfOpenLatticeBox 2} (G : Geometry C a p q fixed base M S g Q P) (h : D ≤ C) :
    Geometry D a p q fixed base M S g Q P :=
  { G with period := h.trans G.period, side := h.trans G.side, gap := (Nat.mul_le_mul_left 6 h).trans G.gap }

variable {C a M S g Q P : ℕ} {p q : Fin n → Site 2} {fixed : Boundary a} {base : HalfOpenLatticeBox 2}

theorem Geometry.clear (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (t : ℕ) :
    ClearOf a S (configuration p R.anchor q t) fixed.anchors (square a) :=
  configuration_clear R G.sourceClear G.targetClear t

theorem Geometry.margin (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (t : ℕ) (i : Fin n) :
    BoundaryMargin a g base (configuration p R.anchor q t i) :=
  configuration_margin R G.gap_le G.sourceMargin G.targetMargin t i

theorem Geometry.fixed_disjoint_pose (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : ℕ) :
    Disjoint fixed.footprints (inputBoundary R ha G.sourceSeparated G.targetSeparated h t).footprints := by
  rw [inputBoundary, Boundary.ofIndexed_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, hv', huv⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (((G.clear R t) i v hv').disjoint_finsetCells (Int.natCast_nonneg _)) hui huv

def wholePose (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : ℕ) : Boundary a :=
  fixed.append (inputBoundary R ha G.sourceSeparated G.targetSeparated h t) (G.fixed_disjoint_pose R ha h t)

def activeRest (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n)) : Boundary a :=
  Boundary.ofIndexed a ((Finset.univ : Finset (Fin n)).erase (movingIndex t))
    (pathEmbedding R ha G.sourceSeparated G.targetSeparated t.val) h
    (erase_disjoint (pathDisjoint R ha G.sourceSeparated G.targetSeparated t.val) (movingIndex t))

theorem Geometry.fixed_disjoint_rest (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n)) :
    Disjoint fixed.footprints (activeRest G R ha h t).footprints := by
  rw [activeRest, Boundary.ofIndexed_footprints]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
  apply Finset.disjoint_left.mp (G.fixed_disjoint_pose R ha h t.val) hu
  rw [inputBoundary, Boundary.ofIndexed_footprints]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩

def stable (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n)) : Boundary a :=
  fixed.append (activeRest G R ha h t) (G.fixed_disjoint_rest R ha h t)

theorem Geometry.stable_margin (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n))
    (u : Site 2) (hu : u ∈ (stable G R ha h t).anchors) : BoundaryMargin a g base u := by
  rcases Finset.mem_union.mp hu with hu | hu
  · exact G.fixedMargin u hu
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.margin R t.val i

theorem Geometry.stable_separated (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n))
    (u : Site 2) (hu : u ∈ (stable G R ha h t).anchors) (v : Site 2) (hv : v ∈ (stable G R ha h t).anchors)
    (hne : u ≠ v) : (square a u).SeparatedBy (square a v) (S : ℤ) := by
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact G.fixedSeparated u hu v hv hne
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact ParticleTransportPlan.separated_symm ((G.clear R t.val) i u hu)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (G.clear R t.val) i v hv
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact configuration_separated R G.sourceSeparated G.targetSeparated t.val i j
      (fun he => hne (congrArg (pathEmbedding R ha G.sourceSeparated G.targetSeparated t.val) he))

theorem Geometry.stationary (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ)
    (hM : 0 < M) (t : Fin (2 * n)) : StationaryGeometry C base (stable G R ha h t).anchors (square a) := by
  apply DenseContextMovies.stationary_of_margins (stable G R ha h t) base G.side
    (by have := G.gap; omega) (G.gap.trans G.gap_le) _ (G.stable_margin R ha h t) (G.stable_separated R ha h t)
  intro j
  have hr := reach_nonneg (Q + P) M a a g hM
  have hc : (C : ℤ) ≤ a := by exact_mod_cast G.side
  have hh := G.room j
  have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
  omega

theorem Geometry.stable_fits (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ)
    (hh : ∀ i, M ≤ h i ∧ h i < 2 * M) (t : Fin (2 * n)) :
    (stable G R ha h t).Fits base.finsetCells (20 * M) := by
  apply Boundary.fits_append ha (G.fixed_disjoint_rest R ha h t)
  · exact fun u hu => ⟨G.fixedHeight u hu, DenseContextMovies.square_subset_of_margin (G.fixedMargin u hu)⟩
  · apply Boundary.ofIndexed_fits
    intro i _
    exact ⟨by have := hh i; omega, DenseContextMovies.square_subset_of_margin (G.margin R t.val i)⟩

theorem Geometry.stable_count (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n)) :
    (stable G R ha h t).anchors.card ≤ Q + P := by
  have hr : (activeRest G R ha h t).anchors.card ≤ n := by
    change (((Finset.univ : Finset (Fin n)).erase (movingIndex t)).map _).card ≤ n
    rw [Finset.card_map]
    exact Finset.card_erase_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add G.fixedCount (hr.trans G.activeCount))

theorem Geometry.endpoints_clear (G : Geometry C a p q fixed base M S g Q P)
    (R : FreshParking p q base fixed.anchors (square a) a S M) (ha : 0 < a) (h : Fin n → ℕ) (t : Fin (2 * n))
    (u : Site 2) (hu : u ∈ (stable G R ha h t).anchors) :
    (square a (configuration p R.anchor q t.val (movingIndex t))).SeparatedBy (square a u) (S : ℤ) ∧
    (square a (configuration p R.anchor q (t.val + 1) (movingIndex t))).SeparatedBy (square a u) (S : ℤ) := by
  rcases Finset.mem_union.mp hu with hu | hu
  · exact ⟨(G.clear R t.val) _ u hu, (G.clear R (t.val + 1)) _ u hu⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    exact moving_endpoints_clear_stationary R G.sourceSeparated G.targetSeparated t i (Finset.mem_erase.mp hi).1

theorem exists_context_step_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) →
      ∀ {n a S g Q P : ℕ} {p q : Fin n → Site 2} {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
        (G : Geometry C a p q fixed base (M : ℕ) S g Q P)
        (R : FreshParking p q base fixed.anchors (square a) a S (M : ℕ)) (ha : 0 < a) (h : Fin n → ℕ),
      (∀ i, (M : ℕ) ≤ h i ∧ h i < 2 * (M : ℕ)) → ∀ (start : ℤ) (t : Fin (2 * n)),
      ∃ U : Boundary a, PositiveBoundaryStage palette base.finsetCells (wholePose G R ha h t.val) U ∅ start (20 * (M : ℕ)) ∧
        PhaseMatched (M : ℕ) U (wholePose G R ha h (t.val + 1)) := by
  obtain ⟨C, hC, hmove⟩ := exists_sparseParticleBoundaryMotion_uniform_threshold hpalette
  refine ⟨C, hC, ?_⟩
  intro M hM n a S g Q P p q fixed base G R ha h hh start t
  let f := pathEmbedding R ha G.sourceSeparated G.targetSeparated t.val
  let k := pathEmbedding R ha G.sourceSeparated G.targetSeparated (t.val + 1)
  let active := movingIndex t
  let low := h active
  let high := 4 * (M : ℕ) - low
  have hsum : low + high = 4 * (M : ℕ) := by have := hh active; dsimp [high, low]; omega
  have hH : 5 * (low + high) = 20 * (M : ℕ) := by omega
  have hemit : 20 * (M : ℕ) - high = 16 * (M : ℕ) + low := by have := hh active; dsimp [high, low]; omega
  obtain ⟨hi, ho, hfit, hkfit, hd, ht⟩ := hmove M hM (Q + P) a a g low high base (stable G R ha h t) start
    (f active) (k active) G.period G.side (G.period.trans (hh active).1)
    (by have := G.period; have := hh active; dsimp [high, low]; omega)
    (by rw [hsum]; exact dvd_mul_left _ _) G.gap (G.stable_count R ha h t) le_rfl
    (G.stationary R ha h M.pos t) (by simpa only [hH] using G.stable_fits R ha h hh t)
    (G.margin R t.val active) (G.margin R (t.val + 1) active)
    (configuration_step_residue R G.sourcePhase t) G.room
    (fun u hu => ((G.endpoints_clear R ha h t u hu).1).lower_gap G.isolation)
    (fun u hu => ((G.endpoints_clear R ha h t u hu).2).lower_gap G.isolation)
  have hsubRest : (activeRest G R ha h t).footprints ⊆ (stable G R ha h t).footprints := by
    rw [stable, Boundary.footprints_append]
    exact Finset.subset_union_right
  have hsubFixed : fixed.footprints ⊆ (stable G R ha h t).footprints := by
    rw [stable, Boundary.footprints_append]
    exact Finset.subset_union_left
  have hiRest : Disjoint (activeRest G R ha h t).footprints (Boundary.single a (f active) low).footprints := hi.mono_left hsubRest
  have hoRest : Disjoint (activeRest G R ha h t).footprints (Boundary.single a (k active) low).footprints := ho.mono_left hsubRest
  have hbefore := indexed_erase_append_single_agrees (Finset.univ : Finset (Fin n)) active (Finset.mem_univ _)
    f f h h (erase_disjoint (pathDisjoint R ha G.sourceSeparated G.targetSeparated t.val) active)
    (pathDisjoint R ha G.sourceSeparated G.targetSeparated t.val) (fun _ _ => ⟨rfl, rfl⟩) hiRest
  have hafter := indexed_erase_append_single_agrees (Finset.univ : Finset (Fin n)) active (Finset.mem_univ _)
    f k h h (erase_disjoint (pathDisjoint R ha G.sourceSeparated G.targetSeparated t.val) active)
    (pathDisjoint R ha G.sourceSeparated G.targetSeparated (t.val + 1))
    (fun i hi' => ⟨(configuration_step_unchanged p R.anchor q t i (Finset.mem_erase.mp hi').1).symm, rfl⟩) hoRest
  have hbefore' : ((stable G R ha h t).append (Boundary.single a (f active) low) hi).Agrees (wholePose G R ha h t.val) :=
    DenseContextMovies.external_single_pose_agrees fixed (activeRest G R ha h t) (stable G R ha h t) _ _
      hiRest hi (G.fixed_disjoint_rest R ha h t) (hi.mono_left hsubFixed) (G.fixed_disjoint_pose R ha h t.val)
      ⟨rfl, fun _ _ => rfl⟩ hbefore
  have hafter' : ((stable G R ha h t).append (Boundary.single a (k active) low) ho).Agrees (wholePose G R ha h (t.val + 1)) :=
    DenseContextMovies.external_single_pose_agrees fixed (activeRest G R ha h t) (stable G R ha h t)
      (Boundary.single a (k active) low) _ hoRest ho (G.fixed_disjoint_rest R ha h t) (ho.mono_left hsubFixed)
      (G.fixed_disjoint_pose R ha h (t.val + 1)) ⟨rfl, fun _ _ => rfl⟩ hafter
  let U := (stable G R ha h t).append (Boundary.single a (k active) (20 * (M : ℕ) - high)) ho
  have hstage : PositiveBoundaryStage palette base.finsetCells
      ((stable G R ha h t).append (Boundary.single a (f active) low) hi) U ∅ start (20 * (M : ℕ)) := by
    refine ⟨?_, ?_, Finset.empty_subset _, ?_, by simp, ?_⟩
    · simpa only [hH] using hfit
    · simpa only [hH] using hkfit
    · simpa only [hH] using hd
    · simpa only [hH] using ht
  have hmod : Nat.ModEq (M : ℕ) (20 * (M : ℕ) - high) low := by
    rw [hemit]
    change (16 * (M : ℕ) + low) % (M : ℕ) = low % (M : ℕ)
    simp [Nat.add_mod]
  exact ⟨U, ParticleTransportStages.PositiveBoundaryStage.of_agrees hstage hbefore' ⟨rfl, fun _ _ => rfl⟩,
    (DenseDispersalStages.phase_append_single (b := 20 * (M : ℕ) - high) (c := low)
      (stable G R ha h t) (k active) ho ho hmod).trans (hafter'.phaseMatched _)⟩

theorem exists_context_movie_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) →
      ∀ {n a S g Q P : ℕ} {p q : Fin n → Site 2} {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
        (G : Geometry C a p q fixed base (M : ℕ) S g Q P)
        (R : FreshParking p q base fixed.anchors (square a) a S (M : ℕ)) (ha : 0 < a) (h : Fin n → ℕ),
      (∀ i, (M : ℕ) ≤ h i ∧ h i < 2 * (M : ℕ)) → 0 < n → ∀ start : ℤ,
      ∃ U : Boundary a, PositiveBoundaryStage palette base.finsetCells (wholePose G R ha h 0) U ∅ start
        ((2 * n) * (20 * (M : ℕ))) ∧ PhaseMatched (M : ℕ) U (wholePose G R ha h (2 * n)) := by
  obtain ⟨Cm, hCm, hmove⟩ := exists_context_step_uniform_threshold hpalette
  obtain ⟨Cj, hjoin⟩ := DenseDispersalStages.exists_rebased_movie_uniform_threshold hpalette
  refine ⟨max Cm Cj, hCm.trans_le (Nat.le_max_left _ _), ?_⟩
  intro M hM n a S g Q P p q fixed base G R ha h hh hn start
  have Gm := G.mono (Nat.le_max_left Cm Cj)
  have hja : Cj ≤ a := (Nat.le_max_right _ _).trans G.side
  have hstages (j : ℕ) (hj : j < 2 * n) : ∃ U : Boundary a,
      PositiveBoundaryStage palette base.finsetCells (wholePose G R ha h j) U ∅
        (start + ((j * (20 * (M : ℕ)) : ℕ) : ℤ)) (20 * (M : ℕ)) ∧
      PhaseMatched (M : ℕ) U (wholePose G R ha h (j + 1)) := by
    exact hmove M hM Gm R ha h hh (start + ((j * (20 * (M : ℕ)) : ℕ) : ℤ)) ⟨j, hj⟩
  exact hjoin (M : ℕ) hM a base.finsetCells start (20 * (M : ℕ)) (wholePose G R ha h) (2 * n)
    hja (dvd_mul_left _ _) (by omega) hstages

def transportWidth (Q P a M S g : ℕ) : ℕ :=
  max (ParticleParking.threshold (Q + 2 * P) P a M S)
    ((2 * reach (Q + P) M a a g + (a : ℤ) + 2 * (g : ℤ)).toNat)

theorem transportWidth_room (Q P a M S g : ℕ) :
    2 * reach (Q + P) M a a g + (a : ℤ) + 2 * (g : ℤ) ≤ (transportWidth Q P a M S g : ℤ) := by
  have hc : (2 * reach (Q + P) M a a g + (a : ℤ) + 2 * (g : ℤ)).toNat ≤ transportWidth Q P a M S g :=
    Nat.le_max_right _ _
  exact (Int.self_le_toNat _).trans (by exact_mod_cast hc)

theorem exists_freshParking_of_width (p q : Fin n → Site 2) (a M S g Q P : ℕ) (fixed : Boundary a)
    (base : HalfOpenLatticeBox 2) (hM : 0 < M)
    (hQ : fixed.anchors.card ≤ Q) (hP : n ≤ P)
    (hbase : ∀ j, (transportWidth Q P a M S g : ℤ) ≤ base.upper j - base.lower j) :
    Nonempty (FreshParking p q base fixed.anchors (square a) a S M) := by
  have hcut : (ParticleParking.threshold (Q + 2 * P) P a M S : ℤ) ≤ transportWidth Q P a M S g := by
    exact_mod_cast Nat.le_max_left (ParticleParking.threshold (Q + 2 * P) P a M S)
      (2 * reach (Q + P) M a a g + (a : ℤ) + 2 * (g : ℤ)).toNat
  apply exists_freshParking p q base fixed.anchors (square a) a S M Q P a hM hQ hP
  · intro u _ j
    change u j + (a : ℤ) - u j ≤ (a : ℤ)
    omega
  · intro j
    simpa only [max_self] using hcut.trans (hbase j)

theorem canonical_height_eq {M b c : ℕ} (hb : M ≤ b ∧ b < 2 * M) (hc : M ≤ c ∧ c < 2 * M)
    (hmod : Nat.ModEq M b c) : b = c := by
  have hbmod : b % M = b - M := by
    conv_lhs => rw [show b = M + (b - M) by omega]
    simp [Nat.mod_eq_of_lt (show b - M < M by omega)]
  have hcmod : c % M = c - M := by
    conv_lhs => rw [show c = M + (c - M) by omega]
    simp [Nat.mod_eq_of_lt (show c - M < M by omega)]
  change b % M = c % M at hmod
  rw [hbmod, hcmod] at hmod
  omega

theorem indexed_equiv_agrees {a n : ℕ} (A : Boundary a) (e : Fin n ≃ ↥A.anchors)
    (f : Fin n ↪ Site 2) (h : Fin n → ℕ)
    (hd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => (square a (f i)).finsetCells))
    (hf : ∀ i, f i = (e i).val) (hh : ∀ i, h i = A.height (e i).val) :
    (Boundary.ofIndexed a Finset.univ f h hd).Agrees A := by
  refine ⟨?_, ?_⟩
  · change Finset.univ.map f = A.anchors
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hf]
      exact (e i).property
    · intro hu
      exact ⟨e.symm ⟨u, hu⟩, (hf _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩))⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    rw [Boundary.ofIndexed_height, hh, hf]

/-- Actual transport between two supplied sparse layouts of equal
inventory. ParticleMatching chooses the active indexing; fixed anchors
and literal context heights stay unchanged in every canonical pose. -/
theorem exists_boundary_transport_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) →
      ∀ (a S g Q P : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2) (fixed A B : Boundary a)
        (hFA : Disjoint fixed.footprints A.footprints) (hFB : Disjoint fixed.footprints B.footprints),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → isolation (Q + P) (M : ℕ) a a g ≤ (S : ℤ) →
      fixed.anchors.card ≤ Q → A.anchors.card ≤ P →
      (∀ u ∈ A.anchors, ∀ v ∈ A.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ u ∈ B.anchors, ∀ v ∈ B.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ u ∈ A.anchors, ∀ v ∈ fixed.anchors, (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ u ∈ B.anchors, ∀ v ∈ fixed.anchors, (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ u ∈ A.anchors, BoundaryMargin a g base u) → (∀ u ∈ B.anchors, BoundaryMargin a g base u) →
      (∀ u ∈ fixed.anchors, ∀ v ∈ fixed.anchors, u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ u ∈ fixed.anchors, BoundaryMargin a g base u) →
      (∀ u ∈ fixed.anchors, fixed.height u ≤ 20 * (M : ℕ)) →
      (∀ u ∈ A.anchors, (M : ℕ) ≤ A.height u ∧ A.height u < 2 * (M : ℕ)) →
      (∀ u ∈ B.anchors, (M : ℕ) ≤ B.height u ∧ B.height u < 2 * (M : ℕ)) →
      A.inventory M = B.inventory M → 0 < A.anchors.card →
      (∀ j, (transportWidth Q P a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      ∀ start : ℤ, ∃ U : Boundary a,
      PositiveBoundaryStage palette base.finsetCells (fixed.append A hFA) U ∅ start
        ((2 * A.anchors.card) * (20 * (M : ℕ))) ∧ PhaseMatched (M : ℕ) U (fixed.append B hFB) ∧
      U.inventory M = (fixed.append A hFA).inventory M ∧
        (2 * A.anchors.card) * (20 * (M : ℕ)) ≤ 40 * P * (M : ℕ) := by
  obtain ⟨C, hC, hmovie⟩ := exists_context_movie_uniform_threshold hpalette
  refine ⟨C, hC, ?_⟩
  intro M hM a S g Q P ha base fixed A B hFA hFB hCM hCa hg hgS hIso hQ hP hAS hBS hAC hBC hAM hBM hFS hFM hFH hAH hBH hInv hn hbase start
  obtain ⟨e, he⟩ := Boundary.exists_particle_matching M A B hInv
  let ea : Fin A.anchors.card ≃ ↥A.anchors := A.anchors.equivFin.symm
  let eb := ea.trans e
  let p (i : Fin A.anchors.card) : Site 2 := (ea i).val
  let q (i : Fin A.anchors.card) : Site 2 := (eb i).val
  let h (i : Fin A.anchors.card) : ℕ := A.height (p i)
  have hpi : Function.Injective p := fun _ _ hp => ea.injective (Subtype.ext hp)
  have hqi : Function.Injective q := fun _ _ hq => eb.injective (Subtype.ext hq)
  have G : Geometry C a p q fixed base (M : ℕ) S g Q P :=
    { period := hCM
      side := hCa
      gap := hg
      gap_le := hgS
      isolation := hIso
      fixedCount := hQ
      activeCount := hP
      sourceSeparated := fun i j hij => hAS _ (ea i).property _ (ea j).property (fun hp => hij (hpi hp))
      targetSeparated := fun i j hij => hBS _ (eb i).property _ (eb j).property (fun hq => hij (hqi hq))
      sourceClear := fun i v hv => hAC _ (ea i).property v hv
      targetClear := fun i v hv => hBC _ (eb i).property v hv
      sourceMargin := fun i => hAM _ (ea i).property
      targetMargin := fun i => hBM _ (eb i).property
      sourcePhase := fun i j => (he (ea i)).1 j
      fixedSeparated := hFS
      fixedMargin := hFM
      fixedHeight := hFH
      room := fun j => (transportWidth_room Q P a (M : ℕ) S g).trans (hbase j) }
  obtain ⟨R⟩ := exists_freshParking_of_width p q a (M : ℕ) S g Q P fixed base M.pos hQ hP hbase
  obtain ⟨U, hU, hpU⟩ := hmovie M hM G R ha h (fun i => hAH _ (ea i).property) hn start
  have hs : (inputBoundary R ha G.sourceSeparated G.targetSeparated h 0).Agrees A := by
    apply indexed_equiv_agrees A ea _ h (pathDisjoint R ha G.sourceSeparated G.targetSeparated 0)
    · intro i
      exact congrFun (configuration_start p R.anchor q) i
    · intro i
      rfl
  have ht : (inputBoundary R ha G.sourceSeparated G.targetSeparated h (2 * A.anchors.card)).Agrees B := by
    apply indexed_equiv_agrees B eb _ h (pathDisjoint R ha G.sourceSeparated G.targetSeparated (2 * A.anchors.card))
    · intro i
      exact congrFun (configuration_finish p R.anchor q) i
    · intro i
      exact canonical_height_eq (hAH _ (ea i).property) (hBH _ (eb i).property) (he (ea i)).2
  have hs' := DenseContextMovies.agrees_append_right fixed hs (G.fixed_disjoint_pose R ha h 0) hFA
  have ht' := DenseContextMovies.agrees_append_right fixed ht (G.fixed_disjoint_pose R ha h (2 * A.anchors.card)) hFB
  have hp : PhaseMatched (M : ℕ) U (fixed.append B hFB) := hpU.trans (ht'.phaseMatched _)
  have hUi : U.inventory M = (fixed.append A hFA).inventory M := by
    rw [RealizedParticleReplacement.phase_inventory_eq M hp, Boundary.append_inventory fixed B ha M hFB,
      Boundary.append_inventory fixed A ha M hFA, hInv]
  refine ⟨U, ParticleTransportStages.PositiveBoundaryStage.of_agrees hU hs' ⟨rfl, fun _ _ => rfl⟩, hp, hUi, ?_⟩
  calc
    (2 * A.anchors.card) * (20 * (M : ℕ)) = 40 * A.anchors.card * (M : ℕ) := by ring
    _ ≤ 40 * P * (M : ℕ) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hP)

/-- Prepend actual context-preserving sparse transport to a realized
rule, filling its literal intermediate reserve by a positive join. -/
theorem exists_prepend_transport_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) →
      ∀ {a L H : ℕ} {base : Finset (Site 2)} (fixed source U : Boundary a) (x y : Inventory M) (start : ℤ)
        (R : ReplacementStage palette M base fixed x y (start + (L : ℤ)) H),
      C ≤ a → (M : ℕ) ∣ L → (M : ℕ) ∣ H →
      PositiveBoundaryStage palette base source U ∅ start L → PhaseMatched (M : ℕ) U R.input →
      U.inventory M = source.inventory M →
      ContextReplacement (Replacement palette M) (R.input.inventory M) (R.output.inventory M) →
      ∃ T : ReplacementStage palette M base fixed x y start (L + H), T.input = source ∧
        PhaseMatched (M : ℕ) T.output R.output ∧
        ContextReplacement (Replacement palette M) (T.input.inventory M) (T.output.inventory M) ∧ (M : ℕ) ∣ L + H := by
  obtain ⟨C, happend⟩ := RealizedParticleReplacement.exists_append_matched_uniform_threshold hpalette
  refine ⟨C, ?_⟩
  intro M hM a L H base fixed source U x y start R hCa hML hMH htransport hmatch hinventory hcontext
  have hpositive := happend (M : ℕ) hM hCa hML htransport R.positive hmatch
  have hp : PhaseMatched (M : ℕ) (R.output.shiftHeight L) R.output :=
    (show PhaseMatched (M : ℕ) R.output R.output from ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩).shiftHeight_left hML
  have hi : source.inventory M = fixed.inventory M + x :=
    hinventory.symm.trans ((RealizedParticleReplacement.phase_inventory_eq M hmatch).trans R.inputInventory)
  have ho : (R.output.shiftHeight L).inventory M = fixed.inventory M + y :=
    (RealizedParticleReplacement.phase_inventory_eq M hp).trans R.outputInventory
  let T : ReplacementStage palette M base fixed x y start (L + H) := ⟨source, R.output.shiftHeight L, hpositive, hi, ho⟩
  have hc : ContextReplacement (Replacement palette M) (T.input.inventory M) (T.output.inventory M) := by
    rw [T.inputInventory, T.outputInventory]
    rwa [R.inputInventory, R.outputInventory] at hcontext
  exact ⟨T, rfl, hp, hc, dvd_add hML hMH⟩

theorem exists_prepend_realizes_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) →
      ∀ {a L H : ℕ} {base : Finset (Site 2)} (fixed source U input output : Boundary a) (x y : Inventory M) (start : ℤ),
      C ≤ a → (M : ℕ) ∣ L → (M : ℕ) ∣ H →
      PositiveBoundaryStage palette base source U ∅ start L → PhaseMatched (M : ℕ) U input →
      U.inventory M = source.inventory M →
      RealizedParticleReplacement.Realizes palette M base fixed x y input output (start + (L : ℤ)) H →
      RealizedParticleReplacement.Realizes palette M base fixed x y source output start (L + H) ∧ (M : ℕ) ∣ L + H := by
  obtain ⟨C, hprepend⟩ := exists_prepend_transport_uniform_threshold hpalette
  refine ⟨C, ?_⟩
  intro M hM a L H base fixed source U input output x y start hCa hML hMH ht hp hi hreal
  obtain ⟨R, hRi, hRp, hRc⟩ := hreal
  have hp' : PhaseMatched (M : ℕ) U R.input := by simpa only [hRi] using hp
  obtain ⟨T, hTi, hTp, hTc, hperiod⟩ := hprepend M hM fixed source U x y start R hCa hML hMH ht hp' hi hRc
  exact ⟨⟨T, hTi, hTp.trans hRp, hTc⟩, hperiod⟩

theorem transport_duration_le_period_cube (M n : ℕ) (hn : n ≤ M ^ 2) :
    (2 * n) * (20 * M) ≤ 40 * M ^ 3 := by
  calc
    (2 * n) * (20 * M) = 40 * n * M := by ring
    _ ≤ 40 * M ^ 2 * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hn)
    _ = 40 * M ^ 3 := by ring

theorem transported_replacement_duration_bound (M L H : ℕ)
    (hL : L ≤ 40 * M ^ 3) (hH : H ≤ 48 * M ^ 3 + 4 * M) :
    L + H ≤ 88 * M ^ 3 + 4 * M := by omega

def relationGap (Q a M g : ℕ) : ℕ := max g
  (max (isolation (Q + M ^ 2 + 1) M (a * M) a g).toNat (isolation (Q + M ^ 2) M a a g).toNat)

def relationWidth (Q a M g : ℕ) : ℕ :=
  let S := relationGap Q a M g
  max (ProtectedRelationLayout.layoutWidth Q (M ^ 2) (a * M + max a S + a + M) M S g (a * M) a)
    (transportWidth Q (M ^ 2) a M S g)

theorem relationGap_spec (Q a M g : ℕ) :
    g ≤ relationGap Q a M g ∧
    isolation (Q + M ^ 2 + 1) M (a * M) a g ≤ (relationGap Q a M g : ℤ) ∧
    isolation (Q + M ^ 2) M a a g ≤ (relationGap Q a M g : ℤ) := by
  have h₁ : (isolation (Q + M ^ 2 + 1) M (a * M) a g).toNat ≤ relationGap Q a M g :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have h₂ : (isolation (Q + M ^ 2) M a a g).toNat ≤ relationGap Q a M g :=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  exact ⟨Nat.le_max_left _ _, (Int.self_le_toNat _).trans (by exact_mod_cast h₁),
    (Int.self_le_toNat _).trans (by exact_mod_cast h₂)⟩

theorem relationWidth_spec (Q a M g : ℕ) :
    ProtectedRelationLayout.layoutWidth Q (M ^ 2)
      (a * M + max a (relationGap Q a M g) + a + M) M (relationGap Q a M g) g (a * M) a ≤ relationWidth Q a M g ∧
    transportWidth Q (M ^ 2) a M (relationGap Q a M g) g ≤ relationWidth Q a M g :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

theorem inventoryAtom_modEq (M : ℕ+) (u v : Site 3)
    (h : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (u j) (v j)) : inventoryAtom M u = inventoryAtom M v := by
  unfold inventoryAtom
  congr 1
  funext j
  exact phase_congr M (h j)

theorem tilePacket_modEq (M : ℕ+) (R : Box 3) (p q : Site 2) (z : ℤ)
    (hp : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (p j) (q j)) : tilePacket M R p z = tilePacket M R q z := by
  unfold tilePacket
  apply Finset.sum_congr rfl
  intro o _
  apply inventoryAtom_modEq
  intro j
  refine Fin.cases (Int.ModEq.refl z) (fun k => ?_) j
  exact (hp k).add (Int.ModEq.refl (offsetVector o k))

theorem phaseRow_modEq (M : ℕ+) (axis : Fin 2) (u v : Site 3)
    (hp : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (u j) (v j)) : phaseRow M axis u = phaseRow M axis v := by
  unfold phaseRow
  apply Finset.sum_congr rfl
  intro k _
  apply inventoryAtom_modEq M
  intro j
  have hc : Int.ModEq ((M : ℕ) : ℤ) ((Pi.single axis.succ (k : ℤ) : Site 3) j)
      ((Pi.single axis.succ (k : ℤ) : Site 3) j) := Int.ModEq.refl _
  exact (hp j).add hc

theorem phaseZero_modEq (M : ℕ+) (p q : Site 2)
    (hp : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (p j) (q j)) :
    inventoryAtom M (anchorAtHeight p 0) = inventoryAtom M (anchorAtHeight q 0) := by
  apply inventoryAtom_modEq
  intro j
  exact Fin.cases (Int.ModEq.refl 0) (fun k => hp k) j

end ContinuousRectangleTilings.SparseContextTransport


