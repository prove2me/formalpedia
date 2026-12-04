-- Prove2me | Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
-- name    : RectangleTilingsParticleStageChain
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:11.759766+00:00
-- url     : https://prove2.me/theorems/e2ad8bde-831c-5a8f-9165-ee3ba79cd677
-- title:
--   RectangleTilingsParticleStageChain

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
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins

/-!
# Certificates for finite positive stage chains

Each stage records its literal interval, its particle boundary cuts,
and its protected physical holes. Positive joins preserve the outer
cuts and the actual union of all protected holes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

structure PositiveBoundaryStage {a : ℕ} (P : Finset (Box 3)) (base : Finset (Site 2))
    (input output : Boundary a) (extra : Finset (Site 3)) (start : ℤ) (H : ℕ) : Prop where
  inputFits : input.Fits base H
  outputFits : output.Fits base H
  extraSubset : extra ⊆ tailPrismCells start H base
  reservesDisjoint : Disjoint (input.prefix start) (output.tail start H)
  extrasDisjoint : Disjoint extra (input.prefix start ∪ output.tail start H)
  tile : FiniteRegionTiling P (stageRegion base input output extra start H)

theorem PositiveBoundaryStage.append {a H K : ℕ} {P : Finset (Box 3)} {base : Finset (Site 2)}
    {S U V T : Boundary a} {X Y : Finset (Site 3)} {start : ℤ}
    (hleft : PositiveBoundaryStage P base S U X start H)
    (hright : PositiveBoundaryStage P base V T Y (start + (H : ℤ)) K)
    (hjoin : FiniteRegionTiling P (joinRegion U V start H)) :
    PositiveBoundaryStage P base S (T.shiftHeight H) (X ∪ Y) start (H + K) := by
  have hd := (tailPrismCells_append base start H K).1
  have hcover := (tailPrismCells_append base start H K).2
  have hs := Boundary.prefix_subset hleft.inputFits start
  have hu := Boundary.tail_subset hleft.outputFits start
  have hv := Boundary.prefix_subset hright.inputFits (start + (H : ℤ))
  have ht := Boundary.tail_subset hright.outputFits (start + (H : ℤ))
  have hxs := hleft.extrasDisjoint.mono_right (Finset.subset_union_left (s₂ := U.tail start H))
  have hxu := hleft.extrasDisjoint.mono_right (Finset.subset_union_right (s₁ := S.prefix start))
  have hyv := hright.extrasDisjoint.mono_right
    (Finset.subset_union_left (s₂ := T.tail (start + (H : ℤ)) K))
  have hyt := hright.extrasDisjoint.mono_right
    (Finset.subset_union_right (s₁ := V.prefix (start + (H : ℤ))))
  have hsep : Disjoint (joinRegion U V start H) (X ∪ Y) := by
    unfold joinRegion
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hxu.symm, hd.mono hu hright.extraSubset⟩,
        Finset.disjoint_union_right.mpr ⟨hd.symm.mono hv hleft.extraSubset, hyv.symm⟩⟩
  refine ⟨fun p hp => ⟨(hleft.inputFits p hp).1.trans (Nat.le_add_right _ _), (hleft.inputFits p hp).2⟩,
    Boundary.fits_shiftHeight hright.outputFits H, ?_, ?_, ?_, ?_⟩
  · rw [← hcover]
    exact Finset.union_subset (hleft.extraSubset.trans Finset.subset_union_left)
      (hright.extraSubset.trans Finset.subset_union_right)
  · rw [Boundary.tail_shiftHeight]
    exact hd.mono hs ht
  · rw [Boundary.tail_shiftHeight]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hxs, hd.mono hleft.extraSubset ht⟩,
        Finset.disjoint_union_right.mpr ⟨hd.symm.mono hright.extraSubset hs, hyt⟩⟩
  · apply append_boundary_stages_positive base S U V T X Y start H K hleft.inputFits hleft.outputFits
      hright.inputFits hright.outputFits hleft.extraSubset hright.extraSubset hleft.reservesDisjoint
      hright.reservesDisjoint hleft.tile hright.tile
    rwa [Finset.sdiff_eq_self_iff_disjoint.mpr hsep]

def stageOffset (height : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, height j

@[simp] theorem stageOffset_zero (height : ℕ → ℕ) : stageOffset height 0 = 0 := by
  simp [stageOffset]

theorem stageOffset_succ (height : ℕ → ℕ) (n : ℕ) :
    stageOffset height (n + 1) = stageOffset height n + height n :=
  Finset.sum_range_succ _ _

@[simp] theorem Boundary.shiftHeight_zero {a : ℕ} (S : Boundary a) : S.shiftHeight 0 = S := by
  cases S
  simp [Boundary.shiftHeight]

/-- Compose finitely many literal period-aligned stages with positive
phase-matched joins, retaining every protected hole. -/
theorem exists_positive_boundary_chain_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ)
        (height : ℕ → ℕ) (inputs outputs : ℕ → Boundary a) (holes : ℕ → Finset (Site 3)), C ≤ a →
        ∀ n : ℕ, 0 < n →
        (∀ j < n, M ∣ height j) →
        (∀ j < n, PositiveBoundaryStage P base (inputs j) (outputs j) (holes j)
          (start + (stageOffset height j : ℤ)) (height j)) →
        (∀ j, j + 1 < n → PhaseMatched M (outputs j) (inputs (j + 1))) →
        PositiveBoundaryStage P base (inputs 0) ((outputs (n - 1)).shiftHeight (stageOffset height (n - 1)))
          ((Finset.range n).biUnion holes) start (stageOffset height n) := by
  obtain ⟨C, hjoin⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base start height inputs outputs holes ha n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn hp hstage hnext
    by_cases h0 : n = 0
    · subst n
      simpa [stageOffset] using hstage 0 (by decide)
    · have hn' : 0 < n := Nat.pos_of_ne_zero h0
      have hleft := ih hn' (fun j hj => hp j (by omega))
        (fun j hj => hstage j (by omega)) (fun j hj => hnext j (by omega))
      have hright := hstage n n.lt_succ_self
      have hlast : n - 1 + 1 = n := by omega
      have hmatch := hnext (n - 1) (by omega)
      rw [hlast] at hmatch
      have hperiod (k : ℕ) (hk : k ≤ n) : M ∣ stageOffset height k := by
        unfold stageOffset
        exact Finset.dvd_sum (fun j hj => hp j (by have := Finset.mem_range.mp hj; omega))
      have hmatch' := hmatch.shiftHeight_left (hperiod (n - 1) (by omega))
      have hdepth (p : Site 2)
          (hp' : p ∈ ((outputs (n - 1)).shiftHeight (stageOffset height (n - 1))).anchors) :=
        (hleft.outputFits p hp').1
      have hj' := hjoin M hM a ((outputs (n - 1)).shiftHeight (stageOffset height (n - 1))) (inputs n)
        start (stageOffset height n) 0 ha hdepth (hperiod n le_rfl) (dvd_zero M) hmatch'
      rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hdepth, Nat.add_zero] at hj'
      have hcomp := hleft.append hright hj'
      rw [stageOffset_succ, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      simpa using hcomp

end ContinuousRectangleTilings.ParticleBoundaryStages


