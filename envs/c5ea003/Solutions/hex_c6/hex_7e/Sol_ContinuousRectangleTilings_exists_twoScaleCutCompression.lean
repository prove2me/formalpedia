-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_twoScaleCutCompression
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:52:53.221362+00:00
-- url     : https://prove2.me/submissions/845cc281-e373-4e50-94d1-5ab61f8790ff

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
import Definitions.hex_ca.hex_ef.Def_RectangleTilingsTwoScaleCutCompression

/-! Compress fixed cuts in two scales. Large original gaps keep a
separate compact spacer and stretch on both sides of the spacer. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings





private theorem retained_length (M : ℕ+) (keep : ℕ) (hKeep : 0 < keep) (old : ℤ) (hOld : 0 < old) :
    ∃ gap : ℤ, 0 < gap ∧ min (keep : ℤ) old ≤ gap ∧ gap ≤ old ∧ gap ≤ (keep : ℤ) + M ∧ (M : ℤ) ∣ old - gap := by
  have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
  by_cases h : old ≤ (keep : ℤ)
  · exact ⟨old, hOld, min_le_right _ _, le_rfl, h.trans (by omega), by simp⟩
  · let r := (old - (keep : ℤ)) % (M : ℤ)
    have hr := Int.emod_nonneg (old - (keep : ℤ)) hm.ne'
    have hr' := Int.emod_lt_of_pos (old - (keep : ℤ)) hm
    have hq := Int.ediv_nonneg (show 0 ≤ old - (keep : ℤ) by omega) hm.le
    have hmul := mul_nonneg hm.le hq
    have he := Int.emod_add_mul_ediv (old - (keep : ℤ)) (M : ℤ)
    have hKeep' : (0 : ℤ) < keep := Int.natCast_pos.mpr hKeep
    refine ⟨(keep : ℤ) + r, by dsimp [r]; omega, (min_le_left _ _).trans (by dsimp [r]; omega),
      by dsimp [r]; omega, by dsimp [r]; omega, ?_⟩
    refine ⟨(old - (keep : ℤ)) / (M : ℤ), ?_⟩
    dsimp [r]
    omega

theorem exists_twoScaleCutCompression_p2mProof_8db11a147025 (S : Finset ℤ) (M : ℕ+) (small large threshold shoulder : ℕ)
    (hSmall : 0 < small) (hScale : small ≤ large) (hThreshold : large + (M : ℕ) + 2 * shoulder ≤ threshold)
    (hShoulder : (M : ℕ) ∣ shoulder) : Nonempty (TwoScaleCutCompression S M small large threshold shoulder) := by
  classical
  have hM : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
  have hSmall0 : (0 : ℤ) ≤ small := Int.natCast_nonneg _
  have hScale' : (small : ℤ) ≤ large := Int.ofNat_le.mpr hScale
  have hThreshold' : (large : ℤ) + (M : ℤ) + 2 * (shoulder : ℤ) ≤ threshold := by exact_mod_cast hThreshold
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨⟨id, id, strictMono_id, fun _ => Int.ModEq.refl _, by simp, by simp, by simp, by simp,
      fun _ _ h => (Finset.notMem_empty _ h.1).elim, fun _ _ h => (Finset.notMem_empty _ h.1).elim⟩⟩
  | insert b S hlt ih =>
    have hbS : b ∉ S := fun h => (lt_irrefl b) (hlt b h)
    by_cases hs : S.Nonempty
    · obtain ⟨C⟩ := ih
      let a := S.max' hs
      have haS : a ∈ S := Finset.max'_mem S hs
      have hab : a < b := hlt a haS
      have hMax (x : ℤ) (hx : x ∈ S) : x ≤ a := Finset.le_max' _ _ hx
      let marked : Prop := (threshold : ℤ) < b - a
      let keep := if marked then large else small
      have hKeep : small ≤ keep := by dsimp only [keep]; split_ifs <;> omega
      have hKeepHi : keep ≤ large := by dsimp only [keep]; split_ifs <;> omega
      obtain ⟨gap, hGap, hLow, hHigh, hGapBound, hDiv⟩ := retained_length M keep (hSmall.trans_le hKeep) (b - a) (by omega)
      let k := C.compressed a
      let extra := b - a - gap
      let first : ℤ := if marked then shoulder else extra
      let second := extra - first
      have hExtra : 0 ≤ extra := by dsimp [extra]; omega
      have hLate : marked → 2 * (shoulder : ℤ) ≤ extra := by
        intro h
        have hh : gap ≤ (large : ℤ) + M := by simpa only [keep, if_pos h] using hGapBound
        dsimp [marked] at h
        dsimp [extra]
        omega
      have hFirst : 0 ≤ first := by
        dsimp only [first]
        split_ifs
        · exact Int.natCast_nonneg _
        · exact hExtra
      have hSecond : 0 ≤ second := by
        dsimp only [second, first]
        split_ifs with h
        · have := hLate h
          have hnonneg : (0 : ℤ) ≤ shoulder := Int.natCast_nonneg _
          omega
        · omega
      have hDivFirst : (M : ℤ) ∣ first := by
        dsimp only [first]
        split_ifs
        · exact Int.natCast_dvd_natCast.mpr hShoulder
        · exact hDiv
      have hDivSecond : (M : ℤ) ∣ second := dvd_sub hDiv hDivFirst
      let compress (x : ℤ) := if x = b then k + gap else C.compressed x
      let stretch (u : ℤ) := C.stretch u + (if k < u then first else 0) + (if k + gap - 1 < u then second else 0)
      have hEqOld (x : ℤ) (hx : x ∈ S) : compress x = C.compressed x := by simp [compress, (hlt x hx).ne]
      have hEqNew : compress b = k + gap := by simp [compress]
      have hK (x : ℤ) (hx : x ∈ S) : C.compressed x ≤ k := by
        have h := (C.distances x hx a haS (hMax x hx)).1
        change min (small : ℤ) (a - x) ≤ k - C.compressed x at h
        have hx' := hMax x hx
        omega
      have hSame (u : ℤ) (hu : u ≤ k) : stretch u = C.stretch u := by
        simp only [stretch, if_neg (not_lt_of_ge hu), if_neg (show ¬ k + gap - 1 < u by omega), add_zero]
      have hNew (u : ℤ) (hu : k + gap ≤ u) : stretch u = u + b - (k + gap) := by
        have hone : k < u := by omega
        have htwo : k + gap - 1 < u := by omega
        rw [show stretch u = C.stretch u + first + second by simp only [stretch, if_pos hone, if_pos htwo],
          C.upperTail a haS hMax _ hone.le]
        dsimp [second, extra]
        omega
      have hCard : (↑(insert b S).card : ℤ) = (S.card : ℤ) + 1 := by
        rw [Finset.card_insert_of_notMem hbS, Nat.cast_add, Nat.cast_one]
      have hOldAdj {u v : ℤ} (h : AdjacentLatticeCuts (insert b S) u v) (hu : u ∈ S) (hv : v ∈ S) :
          AdjacentLatticeCuts S u v := ⟨hu, hv, h.2.2.1, fun z hz => h.2.2.2 z (Finset.mem_insert_of_mem hz)⟩
      have hTopAdj {u : ℤ} (h : AdjacentLatticeCuts (insert b S) u b) (hu : u ∈ S) : u = a := by
        rcases h.2.2.2 a (Finset.mem_insert_of_mem haS) with hh | hh
        · exact le_antisymm (hMax u hu) hh
        · exact (not_le_of_gt hab hh).elim
      have hTop (u : ℤ) (hu : u ∈ insert b S) : u ≤ b := by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_rfl
        · exact (hlt u hu).le
      refine ⟨⟨compress, stretch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro u v huv
        have hc := C.mono huv
        dsimp only [stretch]
        split_ifs <;> omega
      · intro u
        have hA : (M : ℤ) ∣ (if k < u then first else 0) := by split_ifs <;> simp [hDivFirst]
        have hB : (M : ℤ) ∣ (if k + gap - 1 < u then second else 0) := by split_ifs <;> simp [hDivSecond]
        simpa only [add_zero] using ((C.phase u).add (Int.modEq_zero_iff_dvd.mpr hA)).add (Int.modEq_zero_iff_dvd.mpr hB)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hEqNew, hNew _ le_rfl]; ring
        · rw [hEqOld u hu, hSame _ (hK u hu)]; exact C.recovers u hu
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hEqNew, hCard, add_mul, one_mul]
          have h := C.bounded a haS
          have hKeep' : (keep : ℤ) ≤ large := Int.ofNat_le.mpr hKeepHi
          change 0 ≤ k ∧ k ≤ (M : ℤ) + S.card * (large + (M : ℤ)) at h
          omega
        · rw [hEqOld u hu, hCard, add_mul, one_mul]
          have h := C.bounded u hu
          omega
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hUb | hu <;> rcases Finset.mem_insert.mp hv with hVb | hv
        · rw [hUb, hVb]
          simp
        · exact (not_le_of_gt (hlt v hv) (hUb ▸ huv)).elim
        · subst v
          rw [hEqOld u hu, hEqNew]
          have huMax := hMax u hu
          have h := C.distances u hu a haS huMax
          have hKeep' : (small : ℤ) ≤ keep := Int.ofNat_le.mpr hKeep
          change min (small : ℤ) (a - u) ≤ k - C.compressed u ∧ _ at h
          omega
        · rw [hEqOld u hu, hEqOld v hv]
          exact C.distances u hu v hv huv
      · intro u hu hMax' v hv
        have he : u = b := by
          rcases Finset.mem_insert.mp hu with he | hu
          · exact he
          · exact (not_le_of_gt (hlt u hu) (hMax' b (Finset.mem_insert_self _ _))).elim
        subst u
        rw [hEqNew] at hv ⊢
        exact hNew _ hv
      · intro u v h hDist
        rcases Finset.mem_insert.mp h.1 with he | hu
        · subst u; exact (not_lt_of_ge (hTop v h.2.1) h.2.2.1).elim
        · rcases Finset.mem_insert.mp h.2.1 with hVb | hv
          · subst v
            have hUa := hTopAdj h hu
            subst u
            rw [hEqOld a haS, hEqNew]
            have hmark : ¬ marked := not_lt_of_ge hDist
            have hh : gap ≤ (small : ℤ) + M := by simpa only [keep, if_neg hmark] using hGapBound
            change k + gap - k ≤ _
            omega
          · rw [hEqOld u hu, hEqOld v hv]
            exact C.small_gap u v (hOldAdj h hu hv) hDist
      · intro u v h hDist
        rcases Finset.mem_insert.mp h.1 with he | hu
        · subst u; exact (not_lt_of_ge (hTop v h.2.1) h.2.2.1).elim
        · rcases Finset.mem_insert.mp h.2.1 with hVb | hv
          · subst v
            have hUa := hTopAdj h hu
            subst u
            rw [hEqOld a haS, hEqNew]
            have hmark : marked := hDist
            have hg : (large : ℤ) ≤ gap := by
              have hlo : min (large : ℤ) (b - a) ≤ gap := by simpa only [keep, if_pos hmark] using hLow
              omega
            refine ⟨by change (large : ℤ) ≤ k + gap - k; omega, ?_, ?_⟩
            · intro t ht hEnd
              change k < t at ht
              have hbase := C.upperTail a haS hMax t ht.le
              have hf : first = (shoulder : ℤ) := by simp [first, hmark]
              simp only [stretch, if_pos ht, hbase, hf]
              split_ifs <;> omega
            · intro t ht hEnd
              change k ≤ t at ht
              have hbase := C.upperTail a haS hMax t ht
              have hskip : ¬ k + gap - 1 < t := by omega
              have hf : first = (shoulder : ℤ) := by simp [first, hmark]
              have hx := hLate hmark
              simp only [stretch, hbase, if_neg hskip, hf, add_zero]
              dsimp [extra] at hx
              split_ifs <;> omega
          · obtain ⟨hG, hL, hR⟩ := C.large_gap u v (hOldAdj h hu hv) hDist
            rw [hEqOld u hu, hEqOld v hv]
            exact ⟨hG, fun t ht hEnd => (hSame t (hEnd.trans (hK v hv))).symm ▸ hL t ht hEnd,
              fun t ht hEnd => (hSame t (hEnd.le.trans (hK v hv))).symm ▸ hR t ht hEnd⟩
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      let k := b % (M : ℤ)
      let compress := fun _ : ℤ => k
      let stretch := fun u : ℤ => u + b - k
      have hK : 0 ≤ k := Int.emod_nonneg _ hM.ne'
      have hKM : k < (M : ℤ) := Int.emod_lt_of_pos _ hM
      have hd : (M : ℤ) ∣ b - k := by
        refine ⟨b / (M : ℤ), ?_⟩
        have h := Int.emod_add_mul_ediv b (M : ℤ)
        dsimp [k]
        omega
      have hNone (u v : ℤ) : ¬ AdjacentLatticeCuts (insert b ∅) u v := by
        intro h
        have hu : u = b := by simpa using h.1
        have hv : v = b := by simpa using h.2.1
        have hlt := h.2.2.1
        omega
      refine ⟨⟨compress, stretch, ?_, ?_, ?_, ?_, ?_, ?_, fun u v h => (hNone u v h).elim,
        fun u v h => (hNone u v h).elim⟩⟩
      · intro u v huv; dsimp [stretch]; omega
      · intro u
        have h := (Int.ModEq.refl (n := (M : ℤ)) u).add (Int.modEq_zero_iff_dvd.mpr hd)
        simpa [stretch, ← add_sub_assoc] using h
      · intro u hu
        have he : u = b := by simpa using hu
        simp [compress, stretch, he]
      · intro u _
        simp [compress]
        omega
      · intro u hu v hv _
        have he : u = b := by simpa using hu
        have he' : v = b := by simpa using hv
        simp [compress, he, he']
      · intro u hu _ v _
        have he : u = b := by simpa using hu
        simp [stretch, compress, he]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_twoScaleCutCompression_p2mProof_8db11a147025 := @ContinuousRectangleTilings.exists_twoScaleCutCompression_p2mProof_8db11a147025
