-- Prove2me | Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
-- name    : RectangleTilingsLiteralArrayStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:05.970275+00:00
-- url     : https://prove2.me/theorems/3c37b562-5459-5076-a6a1-66d962c50170
-- title:
--   RectangleTilingsLiteralArrayStages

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
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift

/-! Phase-matched composition of literal four-dimensional array stages. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

abbrev ArrayCarrier (P : Finset (Box 4)) := ↥P × Site 3

structure ArrayBoundary (P : Finset (Box 4)) (movie : Fin 4) (scale : ℕ) where
  carriers : Finset (ArrayCarrier P)
  height : ArrayCarrier P → ℕ
  disjoint : (carriers : Set (ArrayCarrier P)).PairwiseDisjoint
    (fun p => (arrayFootprint movie ⟨p.1, p.2, 0⟩ scale).finsetCells)

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

def atom (A : ArrayBoundary P movie scale) (p : ArrayCarrier P) : Atom P :=
  ⟨p.1, p.2, A.height p⟩

def below (A : ArrayBoundary P movie scale) (start : ℤ) : Finset (Site 4) :=
  arrayInputPrefix A.carriers movie scale start A.atom

def above (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ) : Finset (Site 4) :=
  arrayOutputTail A.carriers movie scale start height A.atom

def Fits (A : ArrayBoundary P movie scale) (base : Finset (Site 3)) (height : ℕ) : Prop :=
  ∀ p ∈ A.carriers, A.height p ≤ height ∧ (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base

def PhaseMatched (M : ℕ) (A B : ArrayBoundary P movie scale) : Prop :=
  A.carriers = B.carriers ∧ ∀ p ∈ A.carriers, Nat.ModEq M (A.height p) (B.height p)

def shiftHeight (A : ArrayBoundary P movie scale) (k : ℕ) : ArrayBoundary P movie scale :=
  { A with height := fun p => k + A.height p }

def empty (P : Finset (Box 4)) (movie : Fin 4) (scale : ℕ) : ArrayBoundary P movie scale where
  carriers := ∅
  height := fun _ => 0
  disjoint := by simp

theorem below_subset {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (hA : A.Fits base height) (start : ℤ) : A.below start ⊆ extrudedRegion movie start height base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
  have ht : ((A.height p : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr (hA p hp).1
  change u movie < start + (A.height p : ℤ) at hh
  exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by omega, (hA p hp).2 hx⟩

theorem above_subset {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (hA : A.Fits base height) (start : ℤ) : A.above start height ⊆ extrudedRegion movie start height base := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hl, hh, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
  change start + (A.height p : ℤ) ≤ u movie at hl
  change u movie < start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ) at hh
  rw [Nat.cast_sub (hA p hp).1] at hh
  exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, (hA p hp).2 hx⟩

theorem shiftHeight_above (A : ArrayBoundary P movie scale) (start : ℤ) (H K : ℕ) :
    (A.shiftHeight H).above start (H + K) = A.above (start + (H : ℤ)) K := by
  unfold above arrayOutputTail
  apply Finset.biUnion_congr rfl
  intro p _
  simp only [shiftHeight, atom, Nat.add_sub_add_left, Nat.cast_add, add_assoc]
  rfl

theorem shiftHeight_fits {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {K : ℕ}
    (h : A.Fits base K) (H : ℕ) : (A.shiftHeight H).Fits base (H + K) := by
  intro p hp
  exact ⟨Nat.add_le_add_left (h p hp).1 H, (h p hp).2⟩

theorem fits_mono {A : ArrayBoundary P movie scale} {base : Finset (Site 3)} {H K : ℕ}
    (h : A.Fits base H) (hHK : H ≤ K) : A.Fits base K := fun p hp => ⟨(h p hp).1.trans hHK, (h p hp).2⟩

theorem PhaseMatched.join_positive {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ H)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ H) (start : ℤ) :
    FiniteRegionTiling P (A.above start H ∪ B.below (start + (H : ℤ))) := by
  have hNew : B.below (start + (H : ℤ)) = arrayInputPrefix A.carriers movie scale (start + (H : ℤ))
      (fun p => { A.atom p with height := B.height p }) := by
    unfold below arrayInputPrefix
    rw [h.1]
    rfl
  rw [hNew]
  exact (phaseCorrect_arrayBoundaryJoin_positive A.carriers movie M scale H start A.atom B.height
    hM hH hFit h.2 A.disjoint).2



end ArrayBoundary

structure PositiveArrayStage {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (input output : ArrayBoundary P movie scale)
    (reserve : Finset (Site 4)) (start : ℤ) (height : ℕ) : Prop where
  inputFits : input.Fits base height
  outputFits : output.Fits base height
  reserveSubset : reserve ⊆ extrudedRegion movie start height base
  boundaryDisjoint : Disjoint (input.below start) (output.above start height)
  reserveDisjoint : Disjoint reserve (input.below start ∪ output.above start height)
  positive : FiniteRegionTiling P (extrudedRegion movie start height base \
    (reserve ∪ (input.below start ∪ output.above start height)))

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

/-- The interface is filled by the same original array types. This
composes stages even when their two external array inventories differ. -/
theorem append {a b c d : ArrayBoundary P movie scale} {L R : Finset (Site 4)}
    {start : ℤ} {H K M : ℕ}
    (left : PositiveArrayStage base a b L start H)
    (right : PositiveArrayStage base c d R (start + (H : ℤ)) K)
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ M) (hH : M ∣ H) (hPhase : ArrayBoundary.PhaseMatched M b c) :
    PositiveArrayStage base a (d.shiftHeight H) (L ∪ R) start (H + K) := by
  let cut := start + (H : ℤ)
  let first := extrudedRegion movie start H base
  let second := extrudedRegion movie cut K base
  let input := a.below start
  let out := d.above cut K
  let old := b.above start H
  let next := c.below cut
  have hBand : Disjoint first second ∧ first ∪ second = extrudedRegion movie start (H + K) base :=
    extrudedRegion_append movie base start H K
  have hIn : input ⊆ first := ArrayBoundary.below_subset left.inputFits start
  have hOut : out ⊆ second := ArrayBoundary.above_subset right.outputFits cut
  have hOld : old ⊆ first := ArrayBoundary.above_subset left.outputFits start
  have hNext : next ⊆ second := ArrayBoundary.below_subset right.inputFits cut
  have hL : L ⊆ first := left.reserveSubset
  have hR : R ⊆ second := right.reserveSubset
  have hOldDisj : Disjoint old (L ∪ input) := Finset.disjoint_union_right.mpr
    ⟨(Finset.disjoint_union_right.mp left.reserveDisjoint).2.symm, left.boundaryDisjoint.symm⟩
  have hNewDisj : Disjoint next (R ∪ out) := Finset.disjoint_union_right.mpr
    ⟨(Finset.disjoint_union_right.mp right.reserveDisjoint).1.symm, right.boundaryDisjoint⟩
  have hTileL : FiniteRegionTiling P (first \ ((L ∪ input) ∪ old)) := by
    simpa only [Finset.union_assoc] using left.positive
  have hTileR : FiniteRegionTiling P (second \ ((R ∪ out) ∪ next)) := by
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using right.positive
  have hJoin : FiniteRegionTiling P (old ∪ next) :=
    hPhase.join_positive hM hH (fun p hp => (left.outputFits p hp).1) start
  have hTile := FiniteRegionTiling.join_disjoint_stageCuts first second (L ∪ input) (R ∪ out) old next
    hBand.1 (Finset.union_subset hL hIn) (Finset.union_subset hR hOut) hOld hNext
    hOldDisj hNewDisj hTileL hTileR hJoin
  have hTail : (d.shiftHeight H).above start (H + K) = out := d.shiftHeight_above start H K
  refine ⟨ArrayBoundary.fits_mono left.inputFits (Nat.le_add_right _ _),
    ArrayBoundary.shiftHeight_fits right.outputFits H, ?_, ?_, ?_, ?_⟩
  · rw [← hBand.2]
    exact Finset.union_subset (hL.trans Finset.subset_union_left) (hR.trans Finset.subset_union_right)
  · rw [hTail]
    exact hBand.1.mono hIn hOut
  · rw [hTail]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp left.reserveDisjoint).1, hBand.1.mono hL hOut⟩,
        Finset.disjoint_union_right.mpr ⟨hBand.1.symm.mono hR hIn, (Finset.disjoint_union_right.mp right.reserveDisjoint).2⟩⟩
  · rw [hTail, ← hBand.2]
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hTile

/-- A final stage has no outgoing array. Compose it with a periodic
prefix while keeping the literal empty state at the outer boundary. -/
theorem appendFinal {a b c : ArrayBoundary P movie scale} {L R : Finset (Site 4)}
    {start : ℤ} {H K M : ℕ}
    (left : PositiveArrayStage base a b L start H)
    (right : PositiveArrayStage base c (ArrayBoundary.empty P movie scale) R (start + (H : ℤ)) K)
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ M) (hH : M ∣ H) (hPhase : ArrayBoundary.PhaseMatched M b c) :
    PositiveArrayStage base a (ArrayBoundary.empty P movie scale) (L ∪ R) start (H + K) := by
  have h := left.append right hM hH hPhase
  have hTail : ((ArrayBoundary.empty P movie scale).shiftHeight H).above start (H + K) =
      (ArrayBoundary.empty P movie scale).above start (H + K) := by
    simp [ArrayBoundary.above, ArrayBoundary.shiftHeight, ArrayBoundary.empty, arrayOutputTail]
  refine ⟨h.inputFits, by simp [ArrayBoundary.Fits, ArrayBoundary.empty], h.reserveSubset, ?_, ?_, ?_⟩
  · rw [← hTail]
    exact h.boundaryDisjoint
  · rw [← hTail]
    exact h.reserveDisjoint
  · rw [← hTail]
    exact h.positive







end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray


