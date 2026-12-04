-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_capRoomStretch
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:52:00.597292+00:00
-- url     : https://prove2.me/submissions/9651f08b-38c8-4ce9-8359-377bd17bc139

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch

/-! Put the excess width of a room into a finite set of periodic interior jumps. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



theorem capRoomJumps_mono {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ)
    (hShift : ∀ p ∈ I, 0 ≤ stretch p) : Monotone (capRoomJumps I cut stretch) := by
  intro u v huv
  apply Finset.sum_le_sum
  intro p hp
  by_cases h : cut p < u
  · rw [if_pos h, if_pos (h.trans_le huv)]
  · rw [if_neg h]
    split_ifs
    · exact hShift p hp
    · exact le_rfl

theorem capRoomJumps_periodic {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ)
    (M : ℤ) (hShift : ∀ p ∈ I, M ∣ stretch p) (u : ℤ) : M ∣ capRoomJumps I cut stretch u := by
  apply Finset.dvd_sum
  intro p hp
  split_ifs
  · exact hShift p hp
  · exact dvd_zero _

theorem capRoomJumps_width {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ) {u v : ℤ} (huv : u ≤ v) :
    capRoomJumps I cut stretch v - capRoomJumps I cut stretch u =
      ∑ p ∈ I, if u ≤ cut p ∧ cut p < v then stretch p else 0 := by
  rw [capRoomJumps, capRoomJumps, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hu : cut p < u
  · have hv := hu.trans_le huv
    simp [hu, hv, not_le.mpr hu]
  · by_cases hv : cut p < v
    · simp [hu, hv, le_of_not_gt hu]
    · simp [hu, hv]

/-- Redistribute the extra room between two protected cuts, preserving every
original cut and the period on every lattice coordinate. -/
theorem exists_capRoomStretch_p2mProof_471f49ea33f9 {ι : Type} (I : Finset ι) (cut jump : ι → ℤ)
    (M : ℕ+) (f : ℤ → ℤ) (hf : StrictMono f) (hM : ∀ u, f u ≡ u [ZMOD (M : ℤ)])
    (low high : ℤ) (hRoom : low < high)
    (hJump : ∀ p ∈ I, low ≤ cut p ∧ cut p < high ∧ 0 ≤ jump p ∧ (M : ℤ) ∣ jump p)
    (hTotal : ∑ p ∈ I, jump p ≤ f high - f low - (high - low)) :
    ∃ g : ℤ → ℤ, StrictMono g ∧ (∀ u, g u ≡ u [ZMOD (M : ℤ)]) ∧
      (∀ u, u ≤ low ∨ high ≤ u → g u = f u) ∧
      (∀ u v, low ≤ u → u ≤ v → v < high →
        g v - g u = (v - u) + ∑ p ∈ I, if u ≤ cut p ∧ cut p < v then jump p else 0) := by
  let shift := f low - low
  let live (u : ℤ) := u + shift + capRoomJumps I cut jump u
  let g (u : ℤ) := if low < u ∧ u < high then live u else f u
  have hLt : StrictMono live := by
    intro u v huv
    have hj := capRoomJumps_mono I cut jump (fun p hp => (hJump p hp).2.2.1) huv.le
    dsimp only [live]
    omega
  have hAtLow : live low = f low := by
    have h := Finset.sum_eq_zero (s := I) (f := fun p => if cut p < low then jump p else 0)
      (fun p hp => if_neg (not_lt_of_ge (hJump p hp).1))
    change capRoomJumps I cut jump low = 0 at h
    dsimp only [live, shift]
    omega
  have hAtHigh : live high ≤ f high := by
    have h := Finset.sum_congr (s₁ := I) (s₂ := I) rfl
      (f := fun p => if cut p < high then jump p else 0) (g := jump)
      (fun p hp => if_pos (hJump p hp).2.1)
    change capRoomJumps I cut jump high = ∑ p ∈ I, jump p at h
    dsimp only [live, shift]
    omega
  have hEdge (u : ℤ) (hu : u ≤ low ∨ high ≤ u) : g u = f u := by
    have hOut : ¬ (low < u ∧ u < high) := by rcases hu with hu | hu <;> omega
    exact if_neg hOut
  have hInner (u : ℤ) (hl : low ≤ u) (hu : u < high) : g u = live u := by
    rcases hl.eq_or_lt with h | h
    · rw [← h, hEdge low (Or.inl le_rfl), hAtLow]
    · exact if_pos ⟨h, hu⟩
  have hMono : StrictMono g := by
    intro u v huv
    by_cases hu : low < u ∧ u < high
    · by_cases hv : low < v ∧ v < high
      · rw [hInner u hu.1.le hu.2, hInner v hv.1.le hv.2]
        exact hLt huv
      · have hV : high ≤ v := by omega
        rw [hInner u hu.1.le hu.2, hEdge v (Or.inr hV)]
        exact (hLt hu.2).trans_le (hAtHigh.trans (hf.monotone hV))
    · by_cases hv : low < v ∧ v < high
      · have hU : u ≤ low := by omega
        rw [hEdge u (Or.inl hU), hInner v hv.1.le hv.2]
        exact (hf.monotone hU).trans_lt (hAtLow ▸ hLt hv.1)
      · rw [show g u = f u from if_neg hu, show g v = f v from if_neg hv]
        exact hf huv
  refine ⟨g, hMono, ?_, hEdge, ?_⟩
  · intro u
    by_cases hu : low < u ∧ u < high
    · rw [hInner u hu.1.le hu.2]
      have hs : shift ≡ 0 [ZMOD (M : ℤ)] := by
        simpa only [sub_self] using (hM low).sub (Int.ModEq.refl low)
      have hJumpMod : capRoomJumps I cut jump u ≡ 0 [ZMOD (M : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (capRoomJumps_periodic I cut jump _ (fun p hp => (hJump p hp).2.2.2) u)
      simpa only [live, add_zero] using ((Int.ModEq.refl u).add hs).add hJumpMod
    · rw [show g u = f u from if_neg hu]
      exact hM u
  · intro u v hu huv hv
    rw [hInner u hu (huv.trans_lt hv), hInner v (hu.trans huv) hv]
    have hw := capRoomJumps_width I cut jump huv
    dsimp only [live]
    omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_capRoomStretch_p2mProof_471f49ea33f9 := @ContinuousRectangleTilings.exists_capRoomStretch_p2mProof_471f49ea33f9
