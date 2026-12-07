-- Prove2me | solution 1 for BorelGraphMission.expandedWord_weakTargetMatch
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T08:54:53.705657+00:00
-- url     : https://prove2.me/submissions/0a1faf43-4699-4b7a-80ab-6f1c006b5682

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace BorelGraphMission

universe u

private def planeKey {p : ℕ} (t : ZMod p) (x : ZMod p × ZMod p × ZMod p) : ZMod p :=
  2 * t * x.1 + x.2.1

private theorem planeWord_key_val {p : ℕ} (hp : 0 < p)
    (a : ZMod p × ZMod p) (i : Fin (p ^ 2)) :
    (planeKey a.1 (planeWord p a i)).val = i.val / p := by
  have hlt : i.val / p < p := (Nat.div_lt_iff_lt_mul hp).2 (by
    simpa [pow_two] using i.isLt)
  have hkey : planeKey a.1 (planeWord p a i) = ((i.val / p : ℕ) : ZMod p) := by
    simp only [planeKey, planeWord]
    ring
  rw [hkey, ZMod.val_natCast_of_lt hlt]

private theorem planeWord_equation {p : ℕ} (a : ZMod p × ZMod p) (i : Fin (p ^ 2)) :
    a.1 ^ 2 * (planeWord p a i).1 + a.1 * (planeWord p a i).2.1 +
      (planeWord p a i).2.2 = a.2 := by
  simp only [planeWord]
  ring

private theorem planeWord_pos_eq {p : ℕ} (hp : 0 < p) (a : ZMod p × ZMod p)
    {i j : Fin (p ^ 2)} (hkey : i.val / p = j.val / p)
    (hcoord : (planeWord p a i).1 = (planeWord p a j).1) : i = j := by
  have hrem : i.val % p = j.val % p := by
    change ((i.val % p : ℕ) : ZMod p) = ((j.val % p : ℕ) : ZMod p) at hcoord
    have hv := congrArg ZMod.val hcoord
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt i.val hp),
      ZMod.val_natCast_of_lt (Nat.mod_lt j.val hp)] at hv
  apply Fin.ext
  rw [← Nat.mod_add_div i.val p, ← Nat.mod_add_div j.val p, hkey, hrem]

theorem planeWord_injective {p : ℕ} (hp : 0 < p) (a : ZMod p × ZMod p) :
    Function.Injective (planeWord p a) := by
  intro i j hij
  refine planeWord_pos_eq hp a ?_ (congrArg Prod.fst hij)
  simpa only [planeWord_key_val hp] using congrArg (fun w => (planeKey a.1 w).val) hij

private theorem mod_eq_distinct_less_than_twice {p x y z : ℕ}
    (hxy : x < y) (hyz : y < z) (hz : z < 2 * p)
    (hmxy : x % p = y % p) (hmyz : y % p = z % p) : False := by
  by_cases h : y < p
  · rw [Nat.mod_eq_of_lt (hxy.trans h), Nat.mod_eq_of_lt h] at hmxy
    omega
  · have hy : p ≤ y := by omega
    have hzy : p ≤ z := by omega
    have hymod : y % p = y - p := by
      rw [Nat.mod_eq_sub_mod hy, Nat.mod_eq_of_lt (by omega)]
    have hzmod : z % p = z - p := by
      rw [Nat.mod_eq_sub_mod hzy, Nat.mod_eq_of_lt (by omega)]
    omega

theorem orderedPlaneSubsequenceBound (p : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (a b : ZMod p × ZMod p) (hab : a ≠ b) (r : ℕ)
    (h : CommonSubsequence (planeWord p a) (planeWord p b) r) : r ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hpPos : 0 < p := (by decide : 0 < 2).trans hpOdd
  by_contra! hr
  rcases h with ⟨i, j, hi, hj, hmatch⟩
  let q₀ : Fin r := ⟨0, by omega⟩
  let q₁ : Fin r := ⟨1, by omega⟩
  let q₂ : Fin r := ⟨2, by omega⟩
  let P (q : Fin r) := planeWord p a (i q)
  have hA (q : Fin r) : a.1 ^ 2 * (P q).1 + a.1 * (P q).2.1 + (P q).2.2 = a.2 :=
    planeWord_equation a (i q)
  have hB (q : Fin r) : b.1 ^ 2 * (P q).1 + b.1 * (P q).2.1 + (P q).2.2 = b.2 := by
    dsimp [P]
    rw [hmatch q]
    exact planeWord_equation b (j q)
  have ht : a.1 ≠ b.1 := by
    intro ht
    exact hab (Prod.ext ht ((hA q₀).symm.trans (by simpa [ht] using hB q₀)))
  let d := (a.2 - b.2) / (a.1 - b.1)
  have hLine (q : Fin r) : (a.1 + b.1) * (P q).1 + (P q).2.1 = d := by
    apply (eq_div_iff (sub_ne_zero.mpr ht)).2
    linear_combination hA q - hB q
  have hkeyA (q : Fin r) : (planeKey a.1 (P q)).val = (i q).val / p :=
    planeWord_key_val hpPos a (i q)
  have hkeyB (q : Fin r) : (planeKey b.1 (P q)).val = (j q).val / p := by
    dsimp [P]
    rw [hmatch q]
    exact planeWord_key_val hpPos b (j q)
  have hStrict : StrictMono (fun q => (planeKey a.1 (P q)).val) := by
    intro x y hxy
    apply lt_of_le_of_ne
    · simpa only [hkeyA] using (Nat.div_le_div_right (show (i x).val ≤ (i y).val from (hi hxy).le))
    · intro hkeys
      have hK := ZMod.val_injective p hkeys
      have hc : (a.1 - b.1) * ((P x).1 - (P y).1) = 0 := by
        unfold planeKey at hK
        linear_combination hK - hLine x + hLine y
      have hx := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ht))
      exact (ne_of_lt (hi hxy)) (planeWord_pos_eq hpPos a (by simpa only [hkeyA] using hkeys) hx)
  have hMono : Monotone (fun q => (planeKey b.1 (P q)).val) := by
    intro x y hxy
    simpa only [hkeyB] using (Nat.div_le_div_right (show (j x).val ≤ (j y).val from hj.monotone hxy))
  let s (q : Fin r) := (planeKey a.1 (P q)).val + (planeKey b.1 (P q)).val
  have hsumStrict : StrictMono s := by
    intro x y hxy
    exact Nat.add_lt_add_of_lt_of_le (hStrict hxy) (hMono hxy.le)
  have hsumLt (q : Fin r) : s q < 2 * p := by
    have ha := ZMod.val_lt (planeKey a.1 (P q))
    have hb := ZMod.val_lt (planeKey b.1 (P q))
    dsimp [s]
    omega
  have hsumCast (q : Fin r) : (s q : ZMod p) = 2 * d := by
    simp only [s, Nat.cast_add, ZMod.natCast_zmod_val, planeKey]
    linear_combination 2 * hLine q
  have hsumMod (q q' : Fin r) : s q % p = s q' % p := by
    have he := congrArg ZMod.val ((hsumCast q).trans (hsumCast q').symm)
    simpa only [ZMod.val_natCast] using he
  exact mod_eq_distinct_less_than_twice
    (hsumStrict (show q₀ < q₁ from show (0 : ℕ) < 1 by decide))
    (hsumStrict (show q₁ < q₂ from show (1 : ℕ) < 2 by decide))
    (hsumLt q₂) (hsumMod q₀ q₁) (hsumMod q₁ q₂)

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

private def blockIndex {M B : ℕ} (hB : 0 < B) (a : Fin (M * B)) : Fin M :=
  ⟨a.val / B, (Nat.div_lt_iff_lt_mul hB).2 a.isLt⟩

private def withinBlock {M B : ℕ} (hB : 0 < B) (a : Fin (M * B)) : Fin B :=
  ⟨a.val % B, Nat.mod_lt _ hB⟩

private theorem blockIndex_monotone {M B : ℕ} (hB : 0 < B) :
    Monotone (blockIndex (M := M) hB) :=
  fun _ _ h => Nat.div_le_div_right h

private theorem pos_eq_of_blockIndex_withinBlock {M B : ℕ} (hB : 0 < B)
    {a b : Fin (M * B)} (hblock : blockIndex hB a = blockIndex hB b)
    (hwithin : withinBlock hB a = withinBlock hB b) : a = b := by
  apply Fin.ext
  have h₁ : a.val / B = b.val / B := congrArg Fin.val hblock
  have h₂ : a.val % B = b.val % B := congrArg Fin.val hwithin
  rw [← Nat.mod_add_div a.val B, h₁, h₂, Nat.mod_add_div]

private theorem withinBlock_lt_of_same {M B : ℕ} (hB : 0 < B)
    {a b : Fin (M * B)} (hblock : blockIndex hB a = blockIndex hB b) (hab : a < b) :
    withinBlock hB a < withinBlock hB b := by
  have ha := Nat.mod_add_div a.val B
  have hb := Nat.mod_add_div b.val B
  have hdiv : a.val / B = b.val / B := congrArg Fin.val hblock
  change a.val < b.val at hab
  change a.val % B < b.val % B
  rw [hdiv] at ha
  omega

private theorem planeLabel_injective {p : ℕ} (hp : 0 < p) : Function.Injective (planeLabel p) := by
  intro a b h
  have h₁ : a.val / p = b.val / p := by
    have ha : a.val / p < p := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_two] using a.isLt)
    have hb : b.val / p < p := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_two] using b.isLt)
    have hval := congrArg (fun x : ZMod p × ZMod p => x.1.val) h
    change ((a.val / p : ℕ) : ZMod p).val = ((b.val / p : ℕ) : ZMod p).val at hval
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval
  have h₂ : a.val % p = b.val % p := by
    have hval := congrArg (fun x : ZMod p × ZMod p => x.2.val) h
    change ((a.val % p : ℕ) : ZMod p).val = ((b.val % p : ℕ) : ZMod p).val at hval
    simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] using hval
  apply Fin.ext
  rw [← Nat.mod_add_div a.val p, h₁, h₂, Nat.mod_add_div]

private theorem mod_eq_gap {B x y : ℕ} (hlt : x < y) (hrem : x % B = y % B) :
    x + B ≤ y := by
  have hx := Nat.mod_add_div x B
  have hy := Nat.mod_add_div y B
  have hdiv : x / B ≤ y / B := Nat.div_le_div_right hlt.le
  have hdiv' : x / B < y / B := by
    apply lt_of_le_of_ne hdiv
    intro heq
    rw [heq, hrem] at hx
    omega
  have hmul := Nat.mul_le_mul_left B hdiv'
  rw [Nat.mul_succ] at hmul
  omega

private theorem blockIndex_lt_of_rank_mod_eq {M B N : ℕ} (hB : 0 < B)
    {f : Fin N → Fin (M * B)} (hf : StrictMono f) {a b : Fin N}
    (hab : a < b) (hmod : a.val % B = b.val % B) :
    blockIndex hB (f a) < blockIndex hB (f b) := by
  let block := blockIndex hB ∘ f
  have hMono : Monotone block := (blockIndex_monotone hB).comp hf.monotone
  apply lt_of_le_of_ne (hMono hab.le)
  intro heq
  have hab' : a.val < b.val := hab
  have hgap := mod_eq_gap hab' hmod
  let interval (i : Fin (B + 1)) : Fin N := ⟨a.val + i.val, by
    have := i.isLt
    have := b.isLt
    omega⟩
  have member_block (i : Fin (B + 1)) : block (interval i) = block a := by
    have hLo : a ≤ interval i := by
      change a.val ≤ a.val + i.val
      omega
    have hHi : interval i ≤ b := by
      change a.val + i.val ≤ b.val
      have := i.isLt
      omega
    exact le_antisymm ((hMono hHi).trans_eq heq.symm) (hMono hLo)
  have hinj : Function.Injective (fun i : Fin (B + 1) => withinBlock hB (f (interval i))) := by
    intro i j h
    have hSame : block (interval i) = block (interval j) := (member_block i).trans (member_block j).symm
    have hPos := hf.injective (pos_eq_of_blockIndex_withinBlock hB hSame h)
    apply Fin.ext
    have heq' : a.val + i.val = a.val + j.val := congrArg Fin.val hPos
    omega
  have hCard : B + 1 ≤ B := by simpa using Fintype.card_le_of_injective _ hinj
  omega

theorem expandedWordMatchBound (p k : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (i j : Fin k) (hij : i ≠ j) (r : ℕ)
    (h : WeakTargetMatch (expandedWord p k hp.pos i) (expandedWord p k hp.pos j) r) :
    r < 7 * runWordLength (p ^ 2) k := by
  classical
  rcases h with ⟨s, t, hs, ht, hm⟩
  let B := p ^ 2
  let M := runWordLength B k
  have hB : 0 < B := pow_pos hp.pos 2
  have hM : 0 < M := Nat.mul_pos hB (runLength_pos B (k - 1) hB)
  let sb (a : Fin r) : Fin M := blockIndex hB (s a)
  let tb (a : Fin r) : Fin M := blockIndex hB (t a)
  let si (a : Fin r) := withinBlock hB (s a)
  let ti (a : Fin r) := withinBlock hB (t a)
  let sl (a : Fin r) := runWord B k hB i (sb a)
  let tl (a : Fin r) := runWord B k hB j (tb a)
  have hMatch (a : Fin r) :
      planeWord p (planeLabel p (sl a)) (si a) =
        planeWord p (planeLabel p (tl a)) (ti a) := by
    exact hm a
  have hSB : Monotone sb := (blockIndex_monotone hB).comp hs.monotone
  have hTB : Monotone tb := (blockIndex_monotone hB).comp ht
  have hDistinctInBlock {a b : Fin r} (hab : a < b) (hSame : sb a = sb b) :
      t a ≠ t b := by
    intro htEq
    have hw : expandedWord p k hp.pos i (s a) = expandedWord p k hp.pos i (s b) :=
      (hm a).trans ((congrArg _ htEq).trans (hm b).symm)
    have hw' : planeWord p (planeLabel p (sl a)) (si a) =
        planeWord p (planeLabel p (sl b)) (si b) := hw
    have hLabel : sl a = sl b := congrArg (runWord B k hB i) hSame
    rw [hLabel] at hw'
    have hi' := planeWord_injective hp.pos _ hw'
    exact (ne_of_lt (hs hab)) (pos_eq_of_blockIndex_withinBlock hB hSame hi')
  let erased (a : Fin r) : Prop := ∃ c : Fin r, c < a ∧ t c = t a
  let deleted := (Finset.univ : Finset (Fin r)).filter erased
  let kept := (Finset.univ : Finset (Fin r)).filter fun a => ¬ erased a
  have hbStartsBlock {a b : Fin r} (hab : a < b) (hb : erased b) : sb a ≠ sb b := by
    intro hSame
    obtain ⟨c, hcb, hct⟩ := hb
    rcases le_or_gt c a with hca | hac
    · have htEq := le_antisymm (ht hab.le) ((ht hca).trans_eq' hct)
      exact hDistinctInBlock hab hSame htEq
    · have hSame' := le_antisymm (hSB hcb.le) ((hSB hac.le).trans_eq' hSame)
      exact hDistinctInBlock hcb hSame' hct
  have hDeleted : deleted.card ≤ M := by
    have hInj : (↑deleted : Set (Fin r)).InjOn sb := by
      intro a ha b hb heq
      have haz : erased a := (Finset.mem_filter.mp ha).2
      have hbz : erased b := (Finset.mem_filter.mp hb).2
      rcases lt_trichotomy a b with hab | hab | hab
      · exact False.elim (hbStartsBlock hab hbz heq)
      · exact hab
      · exact False.elim (hbStartsBlock hab haz heq.symm)
    simpa using Finset.card_le_card_of_injOn sb
      (fun _ _ => Finset.mem_univ _) hInj
  have hKeptStrict {a b : Fin r} (hab : a < b) (hb : b ∈ kept) : t a < t b := by
    refine lt_of_le_of_ne (ht hab.le) (fun heq => ?_)
    exact (Finset.mem_filter.mp hb).2 ⟨a, hab, heq⟩
  let different := kept.filter fun a => sl a ≠ tl a
  let same := kept.filter fun a => ¬ sl a ≠ tl a
  let level (a : Fin r) : Fin (2 * M) := ⟨(sb a).val + (tb a).val, by
    have hsLt : (sb a).val < M := (sb a).isLt
    have htLt : (tb a).val < M := (tb a).isLt
    omega⟩
  have hLevelPair {a b : Fin r} (heq : level a = level b) : sb a = sb b ∧ tb a = tb b := by
    have hsum : (sb a).val + (tb a).val = (sb b).val + (tb b).val := congrArg Fin.val heq
    rcases le_total a b with hab | hab
    · have ha : (sb a).val ≤ (sb b).val := hSB hab
      have hb : (tb a).val ≤ (tb b).val := hTB hab
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have ha : (sb b).val ≤ (sb a).val := hSB hab
      have hb : (tb b).val ≤ (tb a).val := hTB hab
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hDifferentFiber (c : Fin (2 * M)) : (different.filter (fun a => level a = c)).card ≤ 2 := by
    let S := different.filter fun a => level a = c
    change S.card ≤ 2
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have haLevel : level a = c := (Finset.mem_filter.mp ha).2
      have haDifferent : sl a ≠ tl a :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hPlanes : planeLabel p (sl a) ≠ planeLabel p (tl a) :=
        fun heq => haDifferent (planeLabel_injective hp.pos heq)
      let e := S.orderEmbOfFin rfl
      have he (v : Fin S.card) : e v ∈ S := Finset.orderEmbOfFin_mem S rfl v
      have hPair (v : Fin S.card) : sb (e v) = sb a ∧ tb (e v) = tb a :=
        hLevelPair ((Finset.mem_filter.mp (he v)).2.trans haLevel.symm)
      have hCommon : CommonSubsequence (planeWord p (planeLabel p (sl a)))
          (planeWord p (planeLabel p (tl a))) S.card := by
        refine ⟨si ∘ e, ti ∘ e, ?_, ?_, ?_⟩
        · intro x y hxy
          exact withinBlock_lt_of_same hB ((hPair x).1.trans (hPair y).1.symm)
            (hs (e.strictMono hxy))
        · intro x y hxy
          exact withinBlock_lt_of_same hB ((hPair x).2.trans (hPair y).2.symm)
            (hKeptStrict (e.strictMono hxy) (Finset.mem_filter.mp (Finset.mem_filter.mp (he y)).1).1)
        · intro v
          have hL : sl (e v) = sl a := congrArg (runWord B k hB i) (hPair v).1
          have hR : tl (e v) = tl a := congrArg (runWord B k hB j) (hPair v).2
          simpa only [Function.comp_apply, hL, hR] using hMatch (e v)
      exact orderedPlaneSubsequenceBound p hp hpOdd _ _ hPlanes S.card hCommon
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hDifferent : different.card ≤ 2 * (2 * M) := by
    simpa using Finset.card_le_mul_card_image_of_maps_to
      (fun a _ => Finset.mem_univ (level a)) 2 (fun c _ => hDifferentFiber c)
  let sameOrder := same.orderEmbOfFin rfl
  have hSameMem (a : Fin same.card) : sameOrder a ∈ same :=
    Finset.orderEmbOfFin_mem same rfl a
  have hsSame : StrictMono (s ∘ sameOrder) := hs.comp sameOrder.strictMono
  have htSame : StrictMono (t ∘ sameOrder) := by
    intro a b hab
    exact hKeptStrict (sameOrder.strictMono hab) (Finset.mem_filter.mp (hSameMem b)).1
  let rankResidue (a : Fin same.card) : Fin B := ⟨a.val % B, Nat.mod_lt _ hB⟩
  let C := M / B + 2 * M / (4 * B)
  have hSameFiber (c : Fin B) :
      ((Finset.univ : Finset (Fin same.card)).filter (fun a => rankResidue a = c)).card ≤ C := by
    let S := (Finset.univ : Finset (Fin same.card)).filter (fun a => rankResidue a = c)
    let e := S.orderEmbOfFin rfl
    have heMod (a : Fin S.card) : rankResidue (e a) = c :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl a)).2
    have hCommon : CommonSubsequence (runWord B k hB i) (runWord B k hB j) S.card := by
      refine ⟨sb ∘ sameOrder ∘ e, tb ∘ sameOrder ∘ e, ?_, ?_, ?_⟩
      · intro a b hab
        have hmod : (e a).val % B = (e b).val % B :=
          congrArg Fin.val ((heMod a).trans (heMod b).symm)
        exact blockIndex_lt_of_rank_mod_eq hB hsSame (e.strictMono hab) hmod
      · intro a b hab
        have hmod : (e a).val % B = (e b).val % B :=
          congrArg Fin.val ((heMod a).trans (heMod b).symm)
        exact blockIndex_lt_of_rank_mod_eq hB htSame (e.strictMono hab) hmod
      · intro a
        exact not_ne_iff.mp (Finset.mem_filter.mp (hSameMem (e a))).2
    exact periodicRunSubsequenceBound B k hB i j hij S.card hCommon
  have hSame : same.card ≤ C * B := by
    simpa using Finset.card_le_mul_card_image_of_maps_to
      (fun a _ => Finset.mem_univ (rankResidue a)) C (fun c _ => hSameFiber c)
  have hTotal : deleted.card + kept.card = r := by
    simpa only [deleted, kept, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) erased)
  have hKept : different.card + same.card = kept.card :=
    Finset.card_filter_add_card_filter_not _
  have hBound₁ : (M / B) * B ≤ M := Nat.div_mul_le_self _ _
  have hBound₂ : 4 * ((2 * M / (4 * B)) * B) ≤ 2 * M := by
    simpa only [Nat.mul_assoc, Nat.mul_comm 4, Nat.mul_left_comm B 4] using
      (Nat.div_mul_le_self (2 * M) (4 * B))
  have hCB : C * B = (M / B) * B + (2 * M / (4 * B)) * B := by
    unfold C
    rw [Nat.add_mul]
  change r < 7 * M
  omega

end BorelGraphMission

open BorelGraphMission

theorem solution (p k : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (i j : Fin k) (hij : i ≠ j) (r : ℕ)
    (h : WeakTargetMatch (expandedWord p k hp.pos i) (expandedWord p k hp.pos j) r) :
    r < 7 * runWordLength (p ^ 2) k :=
  expandedWordMatchBound p k hp hpOdd i j hij r h
