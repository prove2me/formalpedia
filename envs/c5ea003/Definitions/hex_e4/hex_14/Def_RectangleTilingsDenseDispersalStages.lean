-- Prove2me | Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
-- name    : RectangleTilingsDenseDispersalStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:36:42.018486+00:00
-- url     : https://prove2.me/theorems/e414e70d-6135-5d3d-8bee-a909ed1b07df
-- title:
--   RectangleTilingsDenseDispersalStages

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
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_63.hex_e4.Def_RectangleTilingsProtectedDenseTransport
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization

/-! # Positive extraction and insertion movies for dense macro packets -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.DenseDispersalStages

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open scoped Classical

theorem agrees_symm {a : ℕ} {S T : Boundary a} (h : S.Agrees T) : T.Agrees S :=
  ⟨h.1.symm, fun p hp => (h.2 p (h.1.symm ▸ hp)).symm⟩

theorem agrees_trans {a : ℕ} {S T U : Boundary a} (h : S.Agrees T) (k : T.Agrees U) : S.Agrees U :=
  ⟨h.1.trans k.1, fun p hp => (h.2 p hp).trans (k.2 p (h.1 ▸ hp))⟩

theorem agrees_append {a : ℕ} {S T A : Boundary a} (h : S.Agrees T)
    (hs : Disjoint S.footprints A.footprints) (ht : Disjoint T.footprints A.footprints) :
    (S.append A hs).Agrees (T.append A ht) := by
  refine ⟨by change S.anchors ∪ A.anchors = T.anchors ∪ A.anchors; rw [h.1], ?_⟩
  intro p _
  change (if p ∈ S.anchors then S.height p else A.height p) =
    if p ∈ T.anchors then T.height p else A.height p
  by_cases hp : p ∈ S.anchors
  · have hp' : p ∈ T.anchors := h.1 ▸ hp
    rw [if_pos hp, if_pos hp']
    exact h.2 p hp
  · have hp' : p ∉ T.anchors := by rwa [← h.1]
    rw [if_neg hp, if_neg hp']

theorem phase_append_single {a M b c : ℕ} (S : Boundary a) (p : Site 2)
    (hb : Disjoint S.footprints (Boundary.single a p b).footprints)
    (hc : Disjoint S.footprints (Boundary.single a p c).footprints) (h : Nat.ModEq M b c) :
    PhaseMatched M (S.append (Boundary.single a p b) hb) (S.append (Boundary.single a p c) hc) := by
  refine ⟨rfl, ?_⟩
  intro q _
  change Nat.ModEq M (if q ∈ S.anchors then S.height q else b)
    (if q ∈ S.anchors then S.height q else c)
  split_ifs
  · exact Nat.ModEq.refl _
  · exact h

variable {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}

structure Geometry (C : ℕ) {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied axis)
    (K : ParkedTargets E p a M S) (base : HalfOpenLatticeBox 2) (g N B₀ : ℕ) : Prop where
  period : C ≤ M
  squareSize : C ≤ a
  gap : 6 * C ≤ g
  gap_le : g ≤ S
  isolation : isolation N M B₀ a g ≤ (S : ℤ)
  carrierMargin : ParticleParking.BoxMargin g base (macroGridBox p a sizes)
  workspaceOut : (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M).upper axis + (g : ℤ) ≤ base.upper axis
  workspaceClear : ∀ i, (denseOutwardWorkspace (macroGridBox p a sizes) axis a S M).SeparatedBy
    (square a (K.anchor i)) (S : ℤ)
  parkedMargin : ∀ i, BoundaryMargin a g base (K.anchor i)
  count : occupied.card + 1 ≤ N
  sideBound : a ≤ B₀
  carrierWidth : ∀ j, (macroGridBox p a sizes).upper j - (macroGridBox p a sizes).lower j ≤ (B₀ : ℤ)
  room : ∀ j, 2 * reach N M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper j - base.lower j

theorem Geometry.mono {C D : ℕ} {p : Site 2} {a M S : ℕ} {E : PeelingOrder occupied axis}
    {K : ParkedTargets E p a M S} {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ}
    (G : Geometry C E K base g N B₀) (h : D ≤ C) : Geometry D E K base g N B₀ :=
  { G with
    period := h.trans G.period
    squareSize := h.trans G.squareSize
    gap := (Nat.mul_le_mul_left 6 h).trans G.gap }

theorem carrier_geometry {C : ℕ} {p : Site 2} {a M S : ℕ} (E : PeelingOrder occupied axis)
    (K : ParkedTargets E p a M S) (ha : 0 < a) (height : Offset sizes → ℕ)
    {base : HalfOpenLatticeBox 2} {g N B₀ : ℕ} (G : Geometry C E K base g N B₀)
    (hM : 0 < M) (t : ℕ) :
    StageGeometry C base (parkedBoundary E K ha height t).anchors (square a) (macroGridBox p a sizes) := by
  have hbase (j : Fin 2) : (C : ℤ) ≤ base.upper j - base.lower j := by
    have hr := reach_nonneg N M B₀ a g hM
    have hc : (C : ℤ) ≤ a := by exact_mod_cast G.squareSize
    have hroom := G.room j
    have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    omega
  have hstatic := ParticleTransportStages.stationaryGeometry_of_indexed
    (parkedIndices occupied t) (parkingEmbedding E K ha) (fun i => height (E.offset i))
    (fun {_} _ {_} _ hij => parking_pairwiseDisjoint E K (Finset.mem_univ _) (Finset.mem_univ _) hij)
    G.squareSize (by have := G.gap; omega) (G.gap.trans G.gap_le) hbase G.parkedMargin K.separated
  have hCg : (C : ℤ) ≤ g := by have := G.gap; exact_mod_cast (show C ≤ g by omega)
  have hCS : 6 * (C : ℤ) ≤ S := by exact_mod_cast G.gap.trans G.gap_le
  have hb : (macroGridBox p a sizes).IsNestedIn base := by
    apply G.carrierMargin.nested
    intro j
    change p j ≤ p j + ((a * (sizes j : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hclear (u : Site 2) (hu : u ∈ (parkedBoundary E K ha height t).anchors) :
      (macroGridBox p a sizes).SeparatedBy (square a u) (6 * (C : ℤ)) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (ParticleTransportPlan.separated_symm (K.clearCarrier i)).lower_gap hCS
  refine ⟨hstatic.baseThick, ?_, hstatic.thick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag
    · exact hb
    · exact hstatic.nested _ (by simpa [holeTags] using ht)
  · intro tag ht j
    cases tag
    · right
      have hm := (G.carrierMargin j).1
      change (C : ℤ) ≤ (macroGridBox p a sizes).lower j - base.lower j
      omega
    · exact hstatic.lowerGap _ (by simpa [holeTags] using ht) j
  · intro tag ht j
    cases tag
    · right
      have hm := (G.carrierMargin j).2
      change (C : ℤ) ≤ base.upper j - (macroGridBox p a sizes).upper j
      omega
    · exact hstatic.upperGap _ (by simpa [holeTags] using ht) j
  · intro u hu v hv hne
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some v => exact hclear v (by simpa [holeTags] using hv)
    | some u =>
      cases v with
      | none => exact ParticleTransportPlan.separated_symm (hclear u (by simpa [holeTags] using hu))
      | some v =>
        exact hstatic.separated u (by simpa [holeTags] using hu) v
          (by simpa [holeTags] using hv) (fun he => hne (congrArg some he))



/-- Positive joins rebase every internal literal boundary to the next
canonical boundary; this fills, rather than discards, the internal cuts. -/
theorem exists_rebased_movie_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ) (H : ℕ)
        (inputs : ℕ → Boundary a) (n : ℕ), C ≤ a → M ∣ H → 0 < n →
        (∀ j < n, ∃ U : Boundary a,
          PositiveBoundaryStage P base (inputs j) U ∅ (start + ((j * H : ℕ) : ℤ)) H ∧
          PhaseMatched M U (inputs (j + 1))) →
        ∃ U : Boundary a, PositiveBoundaryStage P base (inputs 0) U ∅ start (n * H) ∧
          PhaseMatched M U (inputs n) := by
  obtain ⟨C, hchain⟩ := exists_positive_boundary_chain_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base start H inputs n hCa hMH hn hex
  have hall (j : ℕ) : ∃ U : Boundary a, j < n →
      PositiveBoundaryStage P base (inputs j) U ∅ (start + ((j * H : ℕ) : ℤ)) H ∧
      PhaseMatched M U (inputs (j + 1)) := by
    by_cases hj : j < n
    · obtain ⟨U, hstage, hphase⟩ := hex j hj
      exact ⟨U, fun _ => ⟨hstage, hphase⟩⟩
    · exact ⟨inputs (j + 1), fun h => (hj h).elim⟩
  choose outputs hout using hall
  have hresult := hchain M hM a base start (fun _ => H) inputs outputs (fun _ => ∅) hCa n hn
    (fun _ _ => hMH)
    (fun j hj => by simpa only [ParticleTransportStages.stageOffset_constant] using (hout j hj).1)
    (fun j hj => (hout j (by omega)).2)
  have hempty : (Finset.range n).biUnion (fun _ => (∅ : Finset (Site 3))) = ∅ := by ext u; simp
  rw [hempty, ParticleTransportStages.stageOffset_constant, ParticleTransportStages.stageOffset_constant] at hresult
  refine ⟨_, hresult, ?_⟩
  have hphase := (hout (n - 1) (by omega)).2
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at hphase
  exact hphase.shiftHeight_left (dvd_mul_of_dvd_right hMH (n - 1))





end ContinuousRectangleTilings.DenseDispersalStages


