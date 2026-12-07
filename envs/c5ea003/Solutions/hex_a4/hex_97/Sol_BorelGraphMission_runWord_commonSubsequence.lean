-- Prove2me | solution 1 for BorelGraphMission.runWord_commonSubsequence
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T08:54:51.63795+00:00
-- url     : https://prove2.me/submissions/698f0ebd-b157-43fc-aee6-0b36437ecab3

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace BorelGraphMission

universe u

private theorem runLength_pos (B i : ℕ) (hB : 0 < B) : 0 < runLength B i :=
  pow_pos (by omega) _

private theorem runWordLength_factor (B k : ℕ) (i : Fin k) :
    runWordLength B k = B * runLength B i.val * runLength B (k - 1 - i.val) := by
  have hi : i.val ≤ k - 1 := by have := i.isLt; omega
  unfold runWordLength runLength
  rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

private def periodicRank (B length position : ℕ) : ℕ :=
  (position / length / B) * length + position % length

private theorem periodicRank_gap {B length y z : ℕ} (hLength : 0 < length) (hLe : y ≤ z) :
    periodicRank B length y < periodicRank B length z + length := by
  have hDiv : y / length / B ≤ z / length / B :=
    Nat.div_le_div_right (Nat.div_le_div_right hLe)
  have h := Nat.mul_le_mul_right length hDiv
  have hRem := Nat.mod_lt y hLength
  unfold periodicRank
  omega

private theorem periodicRank_lt_of_same {B length y z : ℕ}
    (hLength : 0 < length) (hLt : y < z) (hSame : (y / length) % B = (z / length) % B) :
    periodicRank B length y < periodicRank B length z := by
  have hperiod : y / length / B ≤ z / length / B :=
    Nat.div_le_div_right (Nat.div_le_div_right hLt.le)
  rcases eq_or_lt_of_le hperiod with hEq | hLtPeriod
  · have hRun : y / length = z / length := by
      have hy := Nat.mod_add_div (y / length) B
      rw [hEq, hSame, Nat.mod_add_div] at hy
      exact hy.symm
    have hy := Nat.mod_add_div y length
    have hz := Nat.mod_add_div z length
    rw [hRun] at hy
    unfold periodicRank
    rw [hEq]
    omega
  · have hMul := Nat.mul_le_mul_right length hLtPeriod
    rw [Nat.succ_mul] at hMul
    have hRem := Nat.mod_lt y hLength
    unfold periodicRank
    omega

private theorem periodicRank_lt {B length q position : ℕ} (hB : 0 < B) (hLength : 0 < length)
    (h : position < B * length * q) :
    periodicRank B length position < length * q := by
  have hPeriod : position / length / B < q := by
    apply (Nat.div_lt_iff_lt_mul hB).2
    exact (Nat.div_lt_iff_lt_mul hLength).2 (by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h)
  have hMul := Nat.mul_le_mul_right length hPeriod
  rw [Nat.succ_mul] at hMul
  have hRem := Nat.mod_lt position hLength
  unfold periodicRank
  rw [Nat.mul_comm length q]
  omega

private theorem runWord_commonSubsequence_lt (B k : ℕ) (hB : 0 < B)
    (i j : Fin k) (hij : i < j) (r : ℕ)
    (h : CommonSubsequence (runWord B k hB i) (runWord B k hB j) r) :
    r ≤ runWordLength B k / B + 2 * runWordLength B k / (4 * B) := by
  rcases h with ⟨s, t, hs, ht, hmatch⟩
  let M := runWordLength B k
  let li := runLength B i.val
  let lj := runLength B j.val
  have hli : 0 < li := runLength_pos B i.val hB
  have hlj : 0 < lj := runLength_pos B j.val hB
  have hH : 0 < 4 * B := by omega
  have hMi : M = B * li * runLength B (k - 1 - i.val) := runWordLength_factor B k i
  have hMj : M = B * lj * runLength B (k - 1 - j.val) := runWordLength_factor B k j
  have hMiDiv : M / B = li * runLength B (k - 1 - i.val) := by
    rw [hMi, Nat.mul_assoc, Nat.mul_div_cancel_left _ hB]
  have hMjDiv : M / lj = B * runLength B (k - 1 - j.val) := by
    rw [hMj, Nat.mul_right_comm, Nat.mul_div_cancel _ hlj]
  let rank (a : Fin r) := periodicRank B li (s a).val
  let targetRun (a : Fin r) := (t a).val / lj
  have hRank (a : Fin r) : rank a < M / B := by
    rw [hMiDiv]
    exact periodicRank_lt hB hli (hMi ▸ (s a).isLt)
  have hRun (a : Fin r) : targetRun a < M / lj := by
    rw [hMjDiv]
    apply (Nat.div_lt_iff_lt_mul hlj).2
    rw [Nat.mul_right_comm, ← hMj]
    exact (t a).isLt
  let packed (a : Fin r) := rank a + targetRun a * li
  have hPacked : StrictMono packed := by
    intro a b hab
    have hs' : (s a).val < (s b).val := hs hab
    have ht' : (t a).val ≤ (t b).val := (ht hab).le
    have hRunLe : targetRun a ≤ targetRun b := Nat.div_le_div_right ht'
    rcases eq_or_lt_of_le hRunLe with hEq | hLt
    · have hSame : ((s a).val / li) % B = ((s b).val / li) % B := by
        have ha : ((s a).val / li) % B = targetRun a % B := congrArg Fin.val (hmatch a)
        have hb : ((s b).val / li) % B = targetRun b % B := congrArg Fin.val (hmatch b)
        rw [ha, hb, hEq]
      have hr : rank a < rank b := periodicRank_lt_of_same hli hs' hSame
      unfold packed
      rw [hEq]
      omega
    · have hGap : rank a < rank b + li := periodicRank_gap hli hs'.le
      have hMul := Nat.mul_le_mul_right li hLt
      rw [Nat.succ_mul] at hMul
      unfold packed
      omega
  let embed (a : Fin r) : Fin (M / B + (M / lj) * li) :=
    ⟨packed a, by
      unfold packed
      exact Nat.add_lt_add_of_lt_of_le (hRank a) (Nat.mul_le_mul_right li (hRun a).le)⟩
  have hCard : r ≤ M / B + (M / lj) * li := by
    simpa using Fintype.card_le_of_injective embed (fun a b heq =>
      hPacked.injective (congrArg Fin.val heq))
  have hRatio : li * (4 * B) ≤ lj := by
    change (4 * B) ^ i.val * (4 * B) ≤ (4 * B) ^ j.val
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hH (show i.val.succ ≤ j.val from hij)
  have hCost : (M / lj) * li ≤ M / (4 * B) := by
    apply (Nat.le_div_iff_mul_le hH).2
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hRatio).trans (Nat.div_mul_le_self M lj)
  have hAdd : M / (4 * B) ≤ 2 * M / (4 * B) :=
    Nat.div_le_div_right (by omega)
  change r ≤ M / B + 2 * M / (4 * B)
  omega

theorem periodicRunSubsequenceBound (B k : ℕ) (hB : 0 < B) (i j : Fin k) (hij : i ≠ j)
    (r : ℕ) (h : CommonSubsequence (runWord B k hB i) (runWord B k hB j) r) :
    r ≤ runWordLength B k / B + 2 * runWordLength B k / (4 * B) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact runWord_commonSubsequence_lt B k hB i j hlt r h
  · rcases h with ⟨s, t, hs, ht, hmatch⟩
    exact runWord_commonSubsequence_lt B k hB j i hgt r ⟨t, s, ht, hs, fun a => (hmatch a).symm⟩

end BorelGraphMission

open BorelGraphMission

theorem solution (B k : ℕ) (hB : 0 < B) (i j : Fin k) (hij : i ≠ j)
    (r : ℕ) (h : CommonSubsequence (runWord B k hB i) (runWord B k hB j) r) :
    r ≤ runWordLength B k / B + 2 * runWordLength B k / (4 * B) :=
  periodicRunSubsequenceBound B k hB i j hij r h
