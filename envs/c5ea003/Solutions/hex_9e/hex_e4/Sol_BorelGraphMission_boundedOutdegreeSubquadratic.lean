-- Prove2me | solution 1 for BorelGraphMission.boundedOutdegreeSubquadratic
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:12:12.865352+00:00
-- url     : https://prove2.me/submissions/664dd883-92ec-40bc-9b62-3101f3486385

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.CantorScheme

/- From BorelGraphMission.Words. -/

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


/- From BorelGraphMission.CountableCover. -/

/-
Adapted by Codex for Mathlib c5ea003 from David Benbennick's public
Lusin–Novikov Lean solution on Prove2Me, under Apache-2.0.
https://prove2.me/theorems/56a36182-ad8e-45dd-8475-a3b0c721fc6a
Accepted submission f9fe662d-527c-4889-82f1-90b6df10dbbc.
The mathematical proof follows Forte Shinko's Lusin–Novikov via sigma-ideals.
Changes include targeted imports, omission of unused blueprint sections, and API ports.
-/


set_option autoImplicit false

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-!
# Route to Lusin–Novikov and Feldman–Moore (lemma list, all `sorry`)

Each lemma's docstring gives the proof idea, the Mathlib API (every name checked with `#check`
against Mathlib `0df444a3`), and a size estimate in lines of Lean. See `PLAN.md` for the
narrative.

* §A: **Shinko's Lusin–Novikov theorem**, metric form (F. Shinko, *Lusin–Novikov via σ-ideals*,
  2024; local copy `sources/shinko-lusin-novikov-via-sigma-ideals.pdf`). A continuous map from a
  complete separable metric space with countable fibres is covered by countably many Borel
  partial sections. The proof uses no analytic sets, only closed sets, Borel sets, and Cantor's
  intersection theorem.
* §B: glue to standard Borel spaces, giving (LN-1)…(LN-5) of `Statements.lean`.
* §C: Feldman–Moore, giving (FM) and (FM-group) of `Statements.lean`.
* §D: the CFW-facing consequences: the counting measure `m`, CFW Lemma 3(a), CFW Lemma 3(b), and
  the left-to-right mean swap. These are downstream, not part of LN/FM.
-/
/-! ## §A. Shinko's theorem (metric form) -/
/-- A Borel partial section of `f`: a Borel set on which `f` is injective. -/
def IsBorelSection (f : X → Y) (A : Set X) : Prop :=
  MeasurableSet A ∧ InjOn f A

/-- Shinko's σ-ideal `I`: sets covered by countably many Borel partial sections. -/
def InI (f : X → Y) (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n, IsBorelSection f (S n)) ∧ A ⊆ ⋃ n, S n

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-!
# §A of the Lusin–Novikov route: Shinko's theorem (metric form), proved

Proofs of every theorem in §A (`section Shinko`) of `Solutions.LN.Blueprint`, restated verbatim
in the namespace `CFWPlan.Route.PartA`. The definitions `IsBorelSection`, `InI` and `IsNullFam`
are the Blueprint's (`CFWPlan.Route.*`). The argument follows F. Shinko, *Lusin–Novikov via
σ-ideals* (2024).

Note on names: inside this namespace an unqualified `InI.mono` resolves to
`CFWPlan.Route.PartA.InI.mono` (innermost namespace first), but dot notation `h.mono` on
`h : InI f A` would resolve to the Blueprint's unproved stub `CFWPlan.Route.InI.mono`, so the proofs
below never use dot notation on `InI` / `IsNullFam` hypotheses.
-/
/-! ### A1. The σ-ideal `I` -/
/-- **A1a.** `I` is hereditary. -/
theorem InI.mono {f : X → Y} {A B : Set X} (hB : InI f B) (hAB : A ⊆ B) : InI f A := by
  obtain ⟨S, hS, hBS⟩ := hB
  exact ⟨S, hS, hAB.trans hBS⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A1b.** Borel partial sections are in `I`. -/
theorem inI_of_isBorelSection {f : X → Y} {A : Set X} (hA : IsBorelSection f A) : InI f A :=
  ⟨fun _ => A, fun _ => hA, subset_iUnion (fun _ : ℕ => A) 0⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- The empty set is a Borel partial section. -/
theorem isBorelSection_empty (f : X → Y) : IsBorelSection f ∅ :=
  ⟨MeasurableSet.empty, injOn_empty f⟩

/-- The empty set is in `I`. -/
theorem inI_empty (f : X → Y) : InI f ∅ :=
  inI_of_isBorelSection (isBorelSection_empty f)

/-- **A1c.** `I` is closed under countable unions. -/
theorem InI.iUnion {ι : Type*} [Countable ι] {f : X → Y} {A : ι → Set X}
    (hA : ∀ i, InI f (A i)) : InI f (⋃ i, A i) := by
  choose S hS hAS using hA
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine InI.mono (inI_empty f) ?_
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.1 hx
    exact (IsEmpty.false i).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun m => S (e m).1 (e m).2, fun m => hS _ _, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAS i hi)
    obtain ⟨m, hm⟩ := he (i, n)
    exact mem_iUnion.2 ⟨m, by rw [hm]; exact hn⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Shinko's "null" finite family: a Borel cover `(B i)` of `Y`, indexed like the family,
with each `G i ∩ f⁻¹(B i)` in `I`. A singleton family `{A}` is null iff `A ∈ I`. -/
def IsNullFam {τ : Type*} (f : X → Y) (G : τ → Set X) : Prop :=
  ∃ B : τ → Set Y, (∀ i, MeasurableSet (B i)) ∧ (∀ y, ∃ i, y ∈ B i) ∧
    ∀ i, InI f (G i ∩ f ⁻¹' B i)

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `I` is closed under binary unions. -/
theorem InI.union {f : X → Y} {A B : Set X} (hA : InI f A) (hB : InI f B) : InI f (A ∪ B) := by
  rw [union_eq_iUnion]
  exact InI.iUnion fun b => by cases b <;> assumption

/-! ### A2–A5. Null families -/
/-- **A2a.** A family with an empty member is null. -/
theorem isNullFam_of_eq_empty {τ : Type*} {f : X → Y} {G : τ → Set X} {i₀ : τ}
    (h : G i₀ = ∅) : IsNullFam f G := by
  classical
  refine ⟨fun i => if i = i₀ then univ else ∅, fun i => ?_, fun y => ⟨i₀, by simp⟩,
    fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  · by_cases hi : i = i₀
    · subst hi
      rw [h, empty_inter]
      exact inI_empty f
    · simp only [hi, if_false, preimage_empty, inter_empty]
      exact inI_empty f

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A2b.** A one-member family is null iff its member is in `I`. -/
theorem isNullFam_unique_iff {τ : Type*} [Unique τ] {f : X → Y} {G : τ → Set X} :
    IsNullFam f G ↔ InI f (G default) := by
  constructor
  · rintro ⟨B, -, hcov, hI⟩
    have hB : B default = univ := eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := hcov y
      rwa [Unique.eq_default i] at hi
    have h := hI default
    rwa [hB, preimage_univ, inter_univ] at h
  · intro h
    refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, fun y => ⟨default, mem_univ y⟩,
      fun i => ?_⟩
    rw [Unique.eq_default i, preimage_univ, inter_univ]
    exact h

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A3.** If `G ∘ p` is null for some `p` from a countable type, then `G` is null. -/
theorem IsNullFam.of_comp {σ τ : Type*} [Countable σ] {f : X → Y}
    {G : τ → Set X} (p : σ → τ) (h : IsNullFam f (G ∘ p)) : IsNullFam f G := by
  obtain ⟨B, hBm, hcov, hI⟩ := h
  refine ⟨fun s => ⋃ (t : σ) (_ : p t = s), B t,
    fun s => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hBm t,
    fun y => ?_, fun s => ?_⟩
  · obtain ⟨t, ht⟩ := hcov y
    exact ⟨p t, mem_iUnion₂.2 ⟨t, rfl, ht⟩⟩
  · refine InI.mono (InI.iUnion hI) ?_
    rintro x ⟨hx, hx'⟩
    simp only [mem_preimage, mem_iUnion] at hx'
    obtain ⟨t, rfl, ht⟩ := hx'
    exact mem_iUnion.2 ⟨t, hx, ht⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A4. Shinko's Lemma 1** (duplicate-member form). -/
theorem IsNullFam.of_split {τ : Type*} [Countable τ] [DecidableEq τ] {f : X → Y}
    (hf : Measurable f) {G : τ → Set X} {j k : τ} (hjk : j ≠ k) (hGjk : G j = G k)
    (hU : MeasurableSet (G j)) {ι : Type*} [Countable ι] {V W : ι → Set X}
    (hV : ∀ n, MeasurableSet (V n)) (hW : ∀ n, MeasurableSet (W n))
    (hcov : ∀ x ∈ G j, ∀ x' ∈ G j, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n)
    (h : ∀ n, IsNullFam f (update (update G j (V n)) k (W n))) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  have hj : ∀ n, update (update G j (V n)) k (W n) j = V n := fun n => by
    rw [update_of_ne hjk, update_self]
  have hk : ∀ n, update (update G j (V n)) k (W n) k = W n := fun n => update_self _ _ _
  have ho : ∀ n i, i ≠ j → i ≠ k → update (update G j (V n)) k (W n) i = G i :=
    fun n i hij hik => by rw [update_of_ne hik, update_of_ne hij]
  -- the part of `Y` claimed by the other members
  set O : Set Y := ⋃ (i : τ) (_ : i ≠ j ∧ i ≠ k), ⋃ n, B n i with hO
  have hOm : MeasurableSet O :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun n => hBm n i
  -- the removed part of `G j`
  set R : Set X := (⋃ n, V n ∩ f ⁻¹' B n j) ∪ ⋃ n, W n ∩ f ⁻¹' B n k with hR
  have hRm : MeasurableSet R :=
    (MeasurableSet.iUnion fun n => (hV n).inter (hf (hBm n j))).union
      (MeasurableSet.iUnion fun n => (hW n).inter (hf (hBm n k)))
  have hRI : InI f R := by
    refine InI.union (InI.iUnion fun n => ?_) (InI.iUnion fun n => ?_)
    · have := hBI n j
      rwa [hj] at this
    · have := hBI n k
      rwa [hk] at this
  have hZ : IsBorelSection f ((G j ∩ f ⁻¹' Oᶜ) \ R) := by
    refine ⟨(hU.inter (hf hOm.compl)).diff hRm, ?_⟩
    rintro x ⟨⟨hxU, hxO⟩, hxR⟩ x' ⟨⟨hx'U, -⟩, hx'R⟩ hxx'
    by_contra hne
    obtain ⟨n, hxV, hx'W⟩ := hcov x hxU x' hx'U hne
    obtain ⟨i, hi⟩ := hBcov n (f x)
    by_cases hij : i = j
    · subst hij
      exact hxR (Or.inl (mem_iUnion.2 ⟨n, hxV, hi⟩))
    by_cases hik : i = k
    · subst hik
      refine hx'R (Or.inr (mem_iUnion.2 ⟨n, hx'W, ?_⟩))
      show f x' ∈ B n i
      rw [← hxx']
      exact hi
    · exact hxO (mem_iUnion₂.2 ⟨i, ⟨hij, hik⟩, mem_iUnion.2 ⟨n, hi⟩⟩)
  refine ⟨fun i => if i = j then Oᶜ else if i = k then ∅ else ⋃ n, B n i, fun i => ?_,
    fun y => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact hOm.compl
    · exact MeasurableSet.empty
    · exact MeasurableSet.iUnion fun n => hBm n i
  · by_cases hy : y ∈ O
    · obtain ⟨i, ⟨hij, hik⟩, hyi⟩ := mem_iUnion₂.1 hy
      exact ⟨i, by simp only [hij, hik, if_false]; exact hyi⟩
    · exact ⟨j, by simp only [if_true]; exact hy⟩
  · by_cases hij : i = j
    · subst hij
      simp only [if_true]
      refine InI.mono (InI.union (inI_of_isBorelSection hZ) hRI) ?_
      intro x hx
      by_cases hxR : x ∈ R
      · exact Or.inr hxR
      · exact Or.inl ⟨hx, hxR⟩
    by_cases hik : i = k
    · subst hik
      simp only [hij, if_false, if_true, preimage_empty, inter_empty]
      exact inI_empty f
    · simp only [hij, hik, if_false]
      refine InI.mono (InI.iUnion fun n => hBI n i) ?_
      rintro x ⟨hx, hx'⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
      refine mem_iUnion.2 ⟨n, ?_, hn⟩
      rw [ho n i hij hik]
      exact hx

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A5. Shinko's Lemma 2.** Refine by a countable Borel cover `(A m)` of `Y`. -/
theorem IsNullFam.of_cover {τ : Type*} {f : X → Y} {G : τ → Set X} {ι : Type*} [Countable ι]
    {A : ι → Set Y} (hA : ∀ m, MeasurableSet (A m)) (hAcov : ⋃ m, A m = univ)
    (h : ∀ m, IsNullFam f fun i => G i ∩ f ⁻¹' A m) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  refine ⟨fun i => ⋃ m, A m ∩ B m i,
    fun i => MeasurableSet.iUnion fun m => (hA m).inter (hBm m i), fun y => ?_, fun i => ?_⟩
  · have hy : y ∈ ⋃ m, A m := hAcov.symm ▸ mem_univ y
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    obtain ⟨i, hi⟩ := hBcov m y
    exact ⟨i, mem_iUnion.2 ⟨m, hm, hi⟩⟩
  · refine InI.mono (InI.iUnion fun m => hBI m i) ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨m, ⟨hx, hm⟩, hm'⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A6–A7. Shinko's two observations -/
/-- **A6. Observation 1.** The off-diagonal of a closed `U` is covered by countably many
products `V n × W n` of disjoint closed subsets of `U` of diameter `≤ ε`. -/
theorem exists_split_cover [SeparableSpace X] {U : Set X} (hU : IsClosed U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V W : ℕ → Set X, (∀ n, IsClosed (V n)) ∧ (∀ n, IsClosed (W n)) ∧ (∀ n, V n ⊆ U) ∧
      (∀ n, W n ⊆ U) ∧ (∀ n, Disjoint (V n) (W n)) ∧
      (∀ n, Bornology.IsBounded (V n) ∧ diam (V n) ≤ ε) ∧
      (∀ n, Bornology.IsBounded (W n) ∧ diam (W n) ≤ ε) ∧
      ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ => isClosed_empty, fun _ => isClosed_empty,
      fun _ => empty_subset _, fun _ => empty_subset _, fun _ => disjoint_empty _,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩, fun x => ?_⟩
    exact (IsEmpty.false x).elim
  obtain ⟨d, hd⟩ := exists_dense_seq X
  -- radii
  set ρ : ℕ → ℝ := fun r => ε / (2 * ((r : ℝ) + 1)) with hρ
  have hρpos : ∀ r, 0 < ρ r := fun r => by positivity
  have hρle : ∀ r, 2 * ρ r ≤ ε := fun r => by
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [r.cast_nonneg (α := ℝ)]
    simp only [hρ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the cover indexed by `ℕ × ℕ × ℕ`
  let V' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.1) (ρ i.2.2) else ∅
  let W' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.2.1) (ρ i.2.2) else ∅
  have hsmall : ∀ (c : X) (r : ℕ), Bornology.IsBounded (U ∩ closedBall c (ρ r)) ∧
      diam (U ∩ closedBall c (ρ r)) ≤ ε := fun c r =>
    ⟨isBounded_closedBall.subset inter_subset_right,
      ((diam_mono inter_subset_right isBounded_closedBall).trans
        (diam_closedBall (hρpos r).le)).trans (hρle r)⟩
  have hemp : Bornology.IsBounded (∅ : Set X) ∧ diam (∅ : Set X) ≤ ε :=
    ⟨Bornology.isBounded_empty, by simp [hε.le]⟩
  let e := Denumerable.eqv (ℕ × ℕ × ℕ)
  refine ⟨fun n => V' (e.symm n), fun n => W' (e.symm n), fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · simp only [V']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [W']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [V']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [W']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [V', W']; split_ifs with h
    · refine (closedBall_disjoint_closedBall ?_).mono inter_subset_right inter_subset_right
      linarith
    · exact disjoint_empty _
  · simp only [V']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · simp only [W']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · intro x hx x' hx' hxx'
    have hδ : 0 < dist x x' := dist_pos.2 hxx'
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show 0 < dist x x' / (2 * ε) by positivity)
    have hρr : 4 * ρ r < dist x x' := by
      have : ρ r = ε / 2 * (1 / ((r : ℝ) + 1)) := by
        simp only [hρ]; field_simp
      rw [this]
      have h2 : ε / 2 * (1 / ((r : ℝ) + 1)) < ε / 2 * (dist x x' / (2 * ε)) :=
        mul_lt_mul_of_pos_left hr (by positivity)
      have h3 : ε / 2 * (dist x x' / (2 * ε)) = dist x x' / 4 := by
        field_simp; ring
      linarith
    obtain ⟨p, hp⟩ := hd.exists_dist_lt x (hρpos r)
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x' (hρpos r)
    have hpq : 2 * ρ r < dist (d p) (d q) := by
      have := dist_triangle4 x (d p) (d q) x'
      rw [dist_comm (d q) x'] at this
      linarith
    refine ⟨e (p, q, r), ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply, V', hpq, if_true]
      exact ⟨hx, mem_closedBall.2 hp.le⟩
    · simp only [Equiv.symm_apply_apply, W', hpq, if_true]
      exact ⟨hx', mem_closedBall.2 hq.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A7. Observation 2.** `Y` is a countable union of closed sets of diameter `≤ ε`. -/
theorem exists_small_closed_cover [SeparableSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set Y, (∀ m, IsClosed (A m)) ∧
      (∀ m, Bornology.IsBounded (A m) ∧ diam (A m) ≤ ε) ∧ ⋃ m, A m = univ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => ∅, fun _ => isClosed_empty,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      eq_univ_of_forall fun y => (IsEmpty.false y).elim⟩
  · obtain ⟨d, hd⟩ := exists_dense_seq Y
    refine ⟨fun m => closedBall (d m) (ε / 2), fun m => isClosed_closedBall,
      fun m => ⟨isBounded_closedBall, (diam_closedBall (by positivity)).trans (by linarith)⟩,
      eq_univ_of_forall fun y => ?_⟩
    obtain ⟨m, hm⟩ := hd.exists_dist_lt y (half_pos hε)
    exact mem_iUnion.2 ⟨m, mem_closedBall.2 hm.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A8. One level of the Cantor scheme -/
/-- `Fin.snoc s b` determines `s`. -/
theorem snoc_ne_snoc_of_ne {n : ℕ} {s s' : Fin n → Bool} (h : s ≠ s') (b b' : Bool) :
    (Fin.snoc s b : Fin (n + 1) → Bool) ≠ Fin.snoc s' b' := by
  intro hss
  apply h
  have := congrArg Fin.init hss
  rwa [Fin.init_snoc, Fin.init_snoc] at this

/-- The two children of a node are distinct. -/
theorem snoc_false_ne_snoc_true {n : ℕ} (s : Fin n → Bool) :
    (Fin.snoc s false : Fin (n + 1) → Bool) ≠ Fin.snoc s true := by
  intro hss
  have := congrFun hss (Fin.last n)
  simp only [Fin.snoc_last] at this
  exact Bool.false_ne_true this

/-- The splitting half of **A8**, by induction over the finite set `S` of parents already
split: the parents in `S` have been split into two disjoint small closed children by Shinko's
Lemma 1 (A4 + A6), the others still have both children equal to the parent. -/
theorem exists_split_level [SeparableSpace X] {f : X → Y} (hf : Continuous f) {n : ℕ}
    {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s)) (hF : ¬ IsNullFam f F)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (Fin n → Bool)) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s ∈ S, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ s ∈ S, ∀ b, Bornology.IsBounded (G (Fin.snoc s b)) ∧ diam (G (Fin.snoc s b)) ≤ ε) ∧
      (∀ s ∉ S, ∀ b, G (Fin.snoc s b) = F s) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F ∘ Fin.init, fun t => hFc _, fun h => hF (IsNullFam.of_comp (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) h),
      fun t => subset_rfl, fun s hs => absurd hs (Finset.notMem_empty s),
      fun s hs => absurd hs (Finset.notMem_empty s), fun s _ b => ?_⟩
    simp only [comp_apply, Fin.init_snoc]
  | @insert s S hs ih =>
    obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, hGeq⟩ := ih
    set j : Fin (n + 1) → Bool := Fin.snoc s false with hj
    set k : Fin (n + 1) → Bool := Fin.snoc s true with hk
    have hjk : j ≠ k := snoc_false_ne_snoc_true s
    have hGj : G j = F s := hGeq s hs false
    have hGk : G k = F s := hGeq s hs true
    obtain ⟨V, W, hVc, hWc, hVU, hWU, hVW, hVs, hWs, hcov⟩ := exists_split_cover (hFc s) hε
    have : ∃ m, ¬ IsNullFam f (update (update G j (V m)) k (W m)) := by
      by_contra hcon
      push Not at hcon
      refine hGn (IsNullFam.of_split hf.measurable hjk (hGj.trans hGk.symm)
        (hGj ▸ (hFc s).measurableSet) (fun m => (hVc m).measurableSet)
        (fun m => (hWc m).measurableSet) ?_ hcon)
      rw [hGj]
      exact hcov
    obtain ⟨m, hm⟩ := this
    have hj' : update (update G j (V m)) k (W m) j = V m := by
      rw [update_of_ne hjk, update_self]
    have hk' : update (update G j (V m)) k (W m) k = W m := update_self _ _ _
    have ho : ∀ t, t ≠ j → t ≠ k → update (update G j (V m)) k (W m) t = G t :=
      fun t htj htk => by rw [update_of_ne htk, update_of_ne htj]
    have hos : ∀ s', s' ≠ s → ∀ b,
        update (update G j (V m)) k (W m) (Fin.snoc s' b) = G (Fin.snoc s' b) :=
      fun s' hs' b => ho _ (snoc_ne_snoc_of_ne hs' b false) (snoc_ne_snoc_of_ne hs' b true)
    refine ⟨update (update G j (V m)) k (W m), fun t => ?_, hm, fun t => ?_, fun s' hs' => ?_,
      fun s' hs' b => ?_, fun s' hs' b => ?_⟩
    · by_cases htk : t = k
      · rw [htk, hk']; exact hWc m
      by_cases htj : t = j
      · rw [htj, hj']; exact hVc m
      rw [ho t htj htk]; exact hGc t
    · by_cases htk : t = k
      · rw [htk, hk', hk, Fin.init_snoc]; exact hWU m
      by_cases htj : t = j
      · rw [htj, hj', hj, Fin.init_snoc]; exact hVU m
      rw [ho t htj htk]; exact hGsub t
    · by_cases hss : s' = s
      · subst hss
        rw [← hj, ← hk, hj', hk']
        exact hVW m
      · rw [hos s' hss, hos s' hss]
        exact hGdisj s' (Finset.mem_of_mem_insert_of_ne hs' hss)
    · by_cases hss : s' = s
      · subst hss
        cases b
        · rw [← hj, hj']; exact hVs m
        · rw [← hk, hk']; exact hWs m
      · rw [hos s' hss]
        exact hGsmall s' (Finset.mem_of_mem_insert_of_ne hs' hss) b
    · have hss : s' ≠ s := fun h => hs' (h ▸ Finset.mem_insert_self s S)
      rw [hos s' hss]
      exact hGeq s' (fun h => hs' (Finset.mem_insert_of_mem h)) b

/-- **A8. One level of the Cantor scheme.** -/
theorem exists_next_level [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) {n : ℕ} {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s))
    (hF : ¬ IsNullFam f F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s : Fin n → Bool, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ t, Bornology.IsBounded (G t) ∧ diam (G t) ≤ ε) ∧
      ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ ε ∧ ∀ t, G t ⊆ f ⁻¹' A := by
  obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, -⟩ :=
    exists_split_level hf hFc hF hε Finset.univ
  obtain ⟨A, hAc, hAs, hAcov⟩ := exists_small_closed_cover (Y := Y) hε
  have : ∃ m, ¬ IsNullFam f fun t => G t ∩ f ⁻¹' A m := by
    by_contra hcon
    push Not at hcon
    exact hGn (IsNullFam.of_cover (fun m => (hAc m).measurableSet) hAcov hcon)
  obtain ⟨m, hm⟩ := this
  refine ⟨fun t => G t ∩ f ⁻¹' A m, fun t => (hGc t).inter ((hAc m).preimage hf), hm,
    fun t => inter_subset_left.trans (hGsub t),
    fun s => (hGdisj s (Finset.mem_univ s)).mono inter_subset_left inter_subset_left,
    fun t => ?_, A m, (hAs m).1, (hAs m).2, fun t => inter_subset_right⟩
  have := hGsmall (Fin.init t) (Finset.mem_univ _) (t (Fin.last n))
  rw [Fin.snoc_init_self] at this
  exact ⟨this.1.subset inter_subset_left, (diam_mono inter_subset_left this.1).trans this.2⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A9–A11. The Cantor scheme and the theorem -/
/-- **A9. The Cantor scheme.** -/
theorem exists_cantorScheme [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ F : (n : ℕ) → (Fin n → Bool) → Set X,
      (∀ n s, IsClosed (F n s)) ∧ (∀ n s, (F n s).Nonempty) ∧
      (∀ n (t : Fin (n + 1) → Bool), F (n + 1) t ⊆ F n (Fin.init t)) ∧
      (∀ n s s', s ≠ s' → Disjoint (F n s) (F n s')) ∧
      (∀ (n : ℕ) s, Bornology.IsBounded (F (n + 1) s) ∧
        diam (F (n + 1) s) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
        ∀ s, F (n + 1) s ⊆ f ⁻¹' A) := by
  have step : ∀ n (F : {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}),
      ∃ G : {G : (Fin (n + 1) → Bool) → Set X // (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G},
        (∀ t, G.1 t ⊆ F.1 (Fin.init t)) ∧
        (∀ s : Fin n → Bool, Disjoint (G.1 (Fin.snoc s false)) (G.1 (Fin.snoc s true))) ∧
        (∀ t, Bornology.IsBounded (G.1 t) ∧ diam (G.1 t) ≤ 1 / ((n : ℝ) + 1)) ∧
        ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
          ∀ t, G.1 t ⊆ f ⁻¹' A := by
    intro n F
    obtain ⟨G, hGc, hGn, h1, h2, h3, h4⟩ :=
      exists_next_level hf F.2.1 F.2.2 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨G, hGc, hGn⟩, h1, h2, h3, h4⟩
  choose next hnext using step
  have h0 : ¬ IsNullFam f (fun _ : Fin 0 → Bool => (univ : Set X)) := fun hn =>
    h (isNullFam_unique_iff.1 hn)
  let L : (n : ℕ) → {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F} := fun n =>
    Nat.rec (motive := fun n => {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}) ⟨fun _ => univ, fun _ => isClosed_univ, h0⟩ (fun n F => next n F) n
  have hL : ∀ n, L (n + 1) = next n (L n) := fun n => rfl
  have hdisj : ∀ n (s s' : Fin n → Bool), s ≠ s' → Disjoint ((L n).1 s) ((L n).1 s') := by
    intro n
    induction n with
    | zero => intro s s' hss; exact absurd (Subsingleton.elim s s') hss
    | succ n ih =>
      intro t t' htt
      by_cases hinit : Fin.init t = Fin.init t'
      · obtain ⟨s, a, rfl⟩ : ∃ s a, t = Fin.snoc s a := ⟨_, _, (Fin.snoc_init_self t).symm⟩
        obtain ⟨s', a', rfl⟩ : ∃ s a, t' = Fin.snoc s a :=
          ⟨_, _, (Fin.snoc_init_self t').symm⟩
        rw [Fin.init_snoc, Fin.init_snoc] at hinit
        subst hinit
        rw [hL]
        have key := (hnext n (L n)).2.1 s
        cases a <;> cases a'
        · exact absurd rfl htt
        · exact key
        · exact key.symm
        · exact absurd rfl htt
      · rw [hL]
        exact (ih _ _ hinit).mono ((hnext n (L n)).1 t) ((hnext n (L n)).1 t')
  refine ⟨fun n => (L n).1, fun n s => (L n).2.1 s, fun n s => ?_, fun n t => ?_, hdisj,
    fun n s => ?_, fun n => ?_⟩
  · by_contra hne
    exact (L n).2.2 (isNullFam_of_eq_empty (not_nonempty_iff_eq_empty.1 hne))
  · exact (hnext n (L n)).1 t
  · exact (hnext n (L n)).2.2.1 s
  · exact (hnext n (L n)).2.2.2

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A10. A fibre contains a copy of Cantor space.** -/
theorem exists_injective_cantor_in_fiber [CompleteSpace X] [SeparableSpace X]
    [SeparableSpace Y] {f : X → Y} (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ y : Y, ∃ c : (ℕ → Bool) → X, Injective c ∧ ∀ b, f (c b) = y := by
  obtain ⟨F, hFc, hFne, hFsub, hFdisj, hFdiam, hFimg⟩ := exists_cantorScheme hf h
  -- the prefixes of a branch
  let pre : (ℕ → Bool) → (n : ℕ) → Fin n → Bool := fun b n i => b i
  have hnest : ∀ b n, F (n + 1) (pre b (n + 1)) ⊆ F n (pre b n) := fun b n =>
    hFsub n (pre b (n + 1))
  have hanti : ∀ b, Antitone fun n => F (n + 1) (pre b (n + 1)) := fun b =>
    antitone_nat_of_succ_le fun n => hnest b (n + 1)
  have hne : ∀ b, (⋂ n, F (n + 1) (pre b (n + 1))).Nonempty := fun b =>
    Metric.nonempty_iInter_of_nonempty_biInter (fun n => hFc _ _) (fun n => (hFdiam n _).1)
      (fun N => (hFne _ _).mono (subset_iInter₂ fun n hn => hanti b hn))
      (squeeze_zero (fun n => diam_nonneg) (fun n => (hFdiam n _).2)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  choose c hc using hne
  have hcmem : ∀ b n, c b ∈ F (n + 1) (pre b (n + 1)) := fun b n => mem_iInter.1 (hc b) n
  refine ⟨f (c fun _ => false), c, fun b b' hbb => ?_, fun b => ?_⟩
  · by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hpre : pre b (i + 1) ≠ pre b' (i + 1) := fun hp => hi (congrFun hp (Fin.last i))
    have h1 := hcmem b i
    have h2 := hcmem b' i
    rw [← hbb] at h2
    exact disjoint_left.1 (hFdisj (i + 1) _ _ hpre) h1 h2
  · apply dist_le_zero.1
    refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
    obtain ⟨A, hAb, hAd, hAsub⟩ := hFimg n
    exact (dist_le_diam_of_mem hAb (hAsub _ (hcmem b n)) (hAsub _ (hcmem _ n))).trans hAd

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `ℕ → Bool` is uncountable (Cantor's diagonal argument). -/
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hg fun i => !(g i i)
  have := congrFun hm m
  cases hgm : g m m <;> simp [hgm] at this

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A11. Shinko's Lusin–Novikov theorem, metric form.** -/
theorem inI_univ_of_countable_fibers [CompleteSpace X] [SeparableSpace X] [SeparableSpace Y]
    {f : X → Y} (hf : Continuous f) (hfib : ∀ y, (f ⁻¹' {y}).Countable) : InI f univ := by
  by_contra h
  obtain ⟨y, c, hc, hcy⟩ := exists_injective_cantor_in_fiber hf h
  have := (hfib y).to_subtype
  apply not_countable_nat_bool
  exact Injective.countable (f := fun b => (⟨c b, hcy b⟩ : f ⁻¹' {y}))
    fun b b' hbb => hc (congrArg Subtype.val hbb)

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
alias inI_univ_of_countable_fibers := CFWPlan.Route.PartA.inI_univ_of_countable_fibers

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
/-!
# §B of the Lusin–Novikov route: glue to standard Borel spaces

Proofs of the four §B targets of `Solutions/LN/Blueprint.lean` (section `Glue`), from the metric
form `CFWPlan.Route.inI_univ_of_countable_fibers` (§A11), following the template of Mathlib's
proof of `MeasurableSet.image_of_measurable_injOn`.
-/
/-- §A11 for Polish spaces with their Borel σ-algebras: endow both spaces with complete metrics
(`upgradeIsCompletelyMetrizable`, whose topology is the given one by `replaceTopology`) and
apply the metric form. -/
theorem exists_injOn_cover_of_continuous {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨S, hS, hcov⟩ := CFWPlan.Route.inI_univ_of_countable_fibers (X := X) (Y := Y) hf hfib
  exact ⟨S, fun n => (hS n).1, fun n => (hS n).2, univ_subset_iff.1 hcov⟩

end CFWPlan.Route.PartB
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
/-- **B1 = (LN-1).** -/
theorem exists_injOn_cover_of_countable_fibers {f : X → Y} (hf : Measurable f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  obtain ⟨tX, hbX, hpX⟩ := ‹StandardBorelSpace X›.polish
  obtain ⟨tY, hbY, hpY⟩ := ‹StandardBorelSpace Y›.polish
  obtain ⟨t', ht'X, hf', hp'⟩ := hf.exists_continuous
  have hb' : @BorelSpace X t' _ :=
    ⟨by rw [hbX.measurable_eq, borel_eq_borel_of_le hp' hpX ht'X]⟩
  exact @exists_injOn_cover_of_continuous X Y t' hp' _ hb' tY hpY _ hbY f hf' hfib

end CFWPlan.Route.PartB
end


/- From BorelGraphMission.CountableProjection. -/

set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u v

/-- The projection of a Borel set with countable vertical sections is Borel. -/
theorem lusinNovikov_projection {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set (X × Y)) (hP : MeasurableSet P)
    (hSections : ∀ x : X, ({y : Y | (x, y) ∈ P} : Set Y).Countable) :
    MeasurableSet (Prod.fst '' P) := by
  letI : StandardBorelSpace P := hP.standardBorel
  let g : P → X := fun z => z.val.1
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  have hfib : ∀ x : X, (g ⁻¹' {x}).Countable := by
    intro x
    refine MapsTo.countable_of_injOn (f := fun z : P => z.val.2) (t := {y | (x, y) ∈ P})
      ?_ ?_ (hSections x)
    · intro z hz
      have hfirst : z.val.1 = x := hz
      change (x, z.val.2) ∈ P
      rw [← hfirst]
      exact z.property
    · intro z hz w hw heq
      have hz' : z.val.1 = x := hz
      have hw' : w.val.1 = x := hw
      exact Subtype.ext (Prod.ext (hz'.trans hw'.symm) heq)
  obtain ⟨A, hAm, hAi, hAu⟩ :=
    CFWPlan.Route.PartB.exists_injOn_cover_of_countable_fibers hg hfib
  have hcover : Prod.fst '' P = ⋃ n, g '' A n := by
    rw [← Set.image_iUnion, hAu, Set.image_univ]
    ext x
    exact ⟨fun ⟨z, hz, heq⟩ => ⟨⟨z,hz⟩,heq⟩,
      fun ⟨z,heq⟩ => ⟨z.val,z.property,heq⟩⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun n => (hAm n).image_of_measurable_injOn hg (hAi n)

theorem measurableSet_exists_rel {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hSection : ∀ x, {y | R x y}.Countable) :
    MeasurableSet {x : X | ∃ y : Y, R x y} := by
  have h := lusinNovikov_projection {p : X × Y | R p.1 p.2} hR hSection
  convert h using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨⟨x',y⟩,hy,heq⟩ => ⟨y,heq ▸ hy⟩⟩

end BorelGraphMission


/- From BorelGraphMission.ColorRounds. -/

set_option autoImplicit false

namespace BorelGraphMission.WordRecoloring

open Set

universe u v

section

variable {X : Type u} {A : Type v} {k N : ℕ}
variable (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N)

def display (p : X → Fin N) (x : X) : A :=
  W (c x) (p x)

def clash (p : X → Fin N) (x : X) : Prop :=
  ∃ y : X, D.Arc x y ∧ display c W p x = display c W p y

def advance (j : Fin N) : Fin N :=
  if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else j

noncomputable def next (p : X → Fin N) (x : X) : Fin N := by
  classical
  exact if clash D c W p x then advance (p x) else p x

noncomputable def round (hN : 0 < N) : ℕ → X → Fin N
  | 0 => fun _ => ⟨0,hN⟩
  | t+1 => next D c W (round hN t)

theorem round_zero (hN : 0 < N) (x : X) :
    (round D c W hN 0 x).val = 0 := rfl

theorem round_monotone (hN : 0 < N) (x : X) :
    Monotone (fun t => round D c W hN t x) := by
  apply monotone_nat_of_le_succ
  intro t
  change round D c W hN t x ≤ next D c W (round D c W hN t) x
  unfold next advance
  split_ifs
  · exact Nat.le_succ _
  · rfl
  · rfl

theorem round_succ_le (hN : 0 < N) (t : ℕ) (x : X) :
    (round D c W hN (t+1) x).val ≤ (round D c W hN t x).val + 1 := by
  change (next D c W (round D c W hN t) x).val ≤ _
  unfold next advance
  split_ifs <;> simp

theorem round_of_no_clash (hN : 0 < N) (t : ℕ) (x : X)
    (h : ¬ clash D c W (round D c W hN t) x) :
    round D c W hN (t+1) x = round D c W hN t x := by
  change next D c W (round D c W hN t) x = _
  simp [next,h]

theorem round_of_clash (hN : 0 < N) (t : ℕ) (x : X)
    (h : clash D c W (round D c W hN t) x)
    (hnext : (round D c W hN t x).val+1 < N) :
    (round D c W hN (t+1) x).val = (round D c W hN t x).val+1 := by
  change (next D c W (round D c W hN t) x).val = _
  simp [next,advance,h,hnext]

variable [MeasurableSpace X] [StandardBorelSpace X] [Fintype A]

theorem display_fibers (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i}))
    {p : X → Fin N} (hp : Measurable p) (a : A) :
    MeasurableSet (display c W p ⁻¹' {a}) := by
  have h : display c W p ⁻¹' {a} =
      ⋃ i : Fin k, ⋃ j : {j : Fin N // W i j = a}, (c ⁻¹' {i}) ∩ (p ⁻¹' {j.val}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    constructor
    · intro hm
      exact ⟨c x,⟨p x,hm⟩,rfl,rfl⟩
    · rintro ⟨i,j,hi,hj⟩
      rw [display,hi,hj]
      exact j.property
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (hc i).inter (hp (measurableSet_singleton j.val))

theorem measurable_clash (hBorel : D.IsBorel) {n : ℕ} (hOut : D.OutdegreeLE n)
    (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i})) {p : X → Fin N} (hp : Measurable p) :
    MeasurableSet {x : X | clash D c W p x} := by
  apply measurableSet_exists_rel
  · have he : {xy : X × X | display c W p xy.1 = display c W p xy.2} =
        ⋃ a : A, (display c W p ⁻¹' {a}) ×ˢ (display c W p ⁻¹' {a}) := by
      ext xy
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨_,rfl,h.symm⟩, fun ⟨_,h₁,h₂⟩ => h₁.trans h₂.symm⟩
    change MeasurableSet ({xy : X × X | D.Arc xy.1 xy.2} ∩
      {xy : X × X | display c W p xy.1 = display c W p xy.2})
    rw [he]
    exact hBorel.inter (MeasurableSet.iUnion fun a =>
      (display_fibers c W hc hp a).prod (display_fibers c W hc hp a))
  · intro x
    exact (finite_of_encard_le_coe (hOut x)).countable.mono fun _ hy => hy.1

theorem measurable_round (hBorel : D.IsBorel) {n : ℕ} (hOut : D.OutdegreeLE n)
    (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i})) (hN : 0 < N) :
    ∀ t, Measurable (round D c W hN t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    change Measurable (next D c W (round D c W hN t))
    unfold next
    exact Measurable.ite (measurable_clash D c W hBorel hOut hc ih)
      ((measurable_of_finite advance).comp ih) ih

end

end BorelGraphMission.WordRecoloring


/- From BorelGraphMission.ColorWitnesses. -/

set_option autoImplicit false

namespace BorelGraphMission.WordRecoloring

open Set

universe u v

variable {X : Type u} {A : Type v} {k N : ℕ}
variable (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N)

theorem clash_at_every_position (hN : 0 < N) (x : X) (t : ℕ)
    (hLast : (round D c W hN t x).val + 1 = N)
    (hClash : clash D c W (round D c W hN t) x) (j : Fin N) :
    ∃ s : ℕ, s ≤ t ∧ round D c W hN s x = j ∧ clash D c W (round D c W hN s) x := by
  classical
  by_cases hj : j.val + 1 = N
  · exact ⟨t,le_rfl,Fin.ext (by omega),hClash⟩
  have hjt : j.val < (round D c W hN t x).val := by have := j.isLt; omega
  let hit : ∃ q : ℕ, j.val < (round D c W hN q x).val := ⟨t,hjt⟩
  let m := Nat.find hit
  have hm : j.val < (round D c W hN m x).val := Nat.find_spec hit
  have hmt : m ≤ t := Nat.find_min' hit hjt
  have hm0 : 0 < m := by
    by_contra! hn
    rw [show m = 0 by omega, round_zero] at hm
    omega
  let s := m-1
  have hsm : s < Nat.find hit := by change m-1 < m; omega
  have hs : ¬ j.val < (round D c W hN s x).val := Nat.find_min hit hsm
  have he : s+1 = m := by dsimp [s]; omega
  have hstep := round_succ_le D c W hN s x
  rw [he] at hstep
  have hjs : (round D c W hN s x).val = j.val := by omega
  refine ⟨s,by dsimp [s]; omega,Fin.ext hjs,?_⟩
  by_contra hn
  have hStay := round_of_no_clash D c W hN s x hn
  rw [he] at hStay
  exact hs (hStay ▸ hm)

theorem no_clash_at_last (hN : 0 < N) {n : ℕ}
    (hOut : D.OutdegreeLE n) (hc : ∀ x y, D.Arc x y → c x ≠ c y)
    (hMatch : ∀ i j : Fin k, i ≠ j → ∀ r : ℕ, WeakTargetMatch (W i) (W j) r → n*r < N)
    (x : X) (t : ℕ) (hLast : (round D c W hN t x).val + 1 = N) :
    ¬ clash D c W (round D c W hN t) x := by
  classical
  intro hClash
  choose s _ hsPos hsClash using clash_at_every_position D c W hN x t hLast hClash
  choose w hwArc hwDisplay using hsClash
  have hStrict : StrictMono s := by
    intro i j hij
    by_contra! h
    have hh := round_monotone D c W hN x h
    exact (not_le_of_gt hij) (by simpa only [hsPos] using hh)
  let neighbors := (finite_of_encard_le_coe (hOut x)).toFinset
  have hNb : ∀ i : Fin N, w i ∈ neighbors := by
    intro i
    exact (Set.Finite.mem_toFinset _).mpr (hwArc i)
  have hNbCard : neighbors.card ≤ n := by
    have hh := hOut x
    rw [(finite_of_encard_le_coe (hOut x)).encard_eq_coe_toFinset_card] at hh
    exact_mod_cast hh
  have hn : 0 < n := by
    have hne : neighbors.Nonempty := ⟨w ⟨0,hN⟩,hNb ⟨0,hN⟩⟩
    exact (Finset.card_pos.mpr hne).trans_le hNbCard
  let occurrences (y : X) := (Finset.univ : Finset (Fin N)).filter (fun i => w i = y)
  have hFiber (y : X) (hy : y ∈ neighbors) :
      n * (occurrences y).card ≤ N-1 := by
    let I := (occurrences y).orderEmbOfFin (k := (occurrences y).card) rfl
    have hW (j : Fin (occurrences y).card) : w (I j) = y :=
      (Finset.mem_filter.mp ((occurrences y).orderEmbOfFin_mem rfl j)).2
    have hArc : D.Arc x y := (Set.Finite.mem_toFinset _).mp hy
    have hM : WeakTargetMatch (W (c x)) (W (c y)) (occurrences y).card := by
      refine ⟨I,fun i => round D c W hN (s (I i)) y,I.strictMono,?_ ,?_⟩
      · exact (round_monotone D c W hN y).comp (hStrict.comp I.strictMono).monotone
      · intro i
        have he := hwDisplay (I i)
        change W (c x) (round D c W hN (s (I i)) x) =
          W (c (w (I i))) (round D c W hN (s (I i)) (w (I i))) at he
        rw [hsPos,hW] at he
        exact he
    have hr := hMatch (c x) (c y) (hc x y hArc) _ hM
    omega
  have hCount : N = ∑ y ∈ neighbors, (occurrences y).card := by
    simpa [occurrences] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
        (t := neighbors) (f := w) (fun i _ => hNb i))
  have hle : n*N ≤ n*(N-1) := calc
    n*N = ∑ y ∈ neighbors, n * (occurrences y).card := by rw [← Finset.mul_sum, ← hCount]
    _ ≤ ∑ _y ∈ neighbors, (N-1) := Finset.sum_le_sum hFiber
    _ = neighbors.card * (N-1) := by simp
    _ ≤ n*(N-1) := Nat.mul_le_mul_right _ hNbCard
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega : N-1 < N) hn)) hle

end BorelGraphMission.WordRecoloring


/- From BorelGraphMission.Color. -/

/-! Borel recoloring of digraphs with bounded outgoing degree. -/

namespace BorelGraphMission

open WordRecoloring Set

universe u v

private theorem round_stable {X : Type u} {A : Type v} {k N : ℕ}
    (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N) (hN : 0 < N) (x : X) :
    ∃ p : Fin N, ∃ T : ℕ, ∀ t ≥ T, round D c W hN t x = p := by
  classical
  let visited := (Finset.univ : Finset (Fin N)).filter (fun p => ∃ t, round D c W hN t x = p)
  have hm (t : ℕ) : round D c W hN t x ∈ visited := by simp [visited]
  have hne : visited.Nonempty := ⟨_,hm 0⟩
  let p := visited.max' hne
  have hp : p ∈ visited := Finset.max'_mem _ _
  obtain ⟨T,hT⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p,T,fun t ht => le_antisymm (visited.le_max' _ (hm t)) ?_⟩
  rw [← hT]
  exact round_monotone D c W hN x ht

/-- Borel coloring manuscript, Lemma 2.1. The initial `k` colors index the candidate words.
The proof starts at the first position of each word, so the common length is positive. -/
theorem outgoingWordRecoloring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (n k N : ℕ) (hN : 0 < N)
    (hOutdegree : D.OutdegreeLE n) (hColor : D.HasColoring k)
    (A : Type v) [Fintype A] (W : Fin k → Word A N)
    (hMatch : ∀ i j : Fin k, i ≠ j → ∀ r : ℕ,
      WeakTargetMatch (W i) (W j) r → n * r < N) : D.HasColoringWith A := by
  classical
  obtain ⟨c,hcm,hcp⟩ := hColor
  let final : X → Fin N := fun x => Classical.choose (round_stable D c W hN x)
  have hStable (x : X) : ∃ T : ℕ, ∀ t ≥ T, round D c W hN t x = final x :=
    Classical.choose_spec (round_stable D c W hN x)
  let C := display c W final
  have hDisplay (x : X) : ∃ T : ℕ, ∀ t ≥ T, display c W (round D c W hN t) x = C x := by
    obtain ⟨T,hT⟩ := hStable x
    exact ⟨T,fun t ht => by simp only [C,display,hT t ht]⟩
  refine ⟨C,?_,?_⟩
  · intro a
    have hf : C ⁻¹' {a} = ⋃ T : ℕ, ⋂ t : {t : ℕ // T ≤ t},
        display c W (round D c W hN t.val) ⁻¹' {a} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter]
      obtain ⟨T,hT⟩ := hDisplay x
      constructor
      · intro hx
        exact ⟨T,fun t => (hT t.val t.property).trans hx⟩
      · rintro ⟨S,hS⟩
        let t := max T S
        exact (hT t (le_max_left _ _)).symm.trans (hS ⟨t,le_max_right _ _⟩)
    rw [hf]
    exact MeasurableSet.iUnion fun T => MeasurableSet.iInter fun t =>
      display_fibers c W hcm (measurable_round D c W hBorel hOutdegree hcm hN t.val) a
  · intro x y hArc hEqual
    obtain ⟨S,hS⟩ := hStable x
    obtain ⟨T,hT⟩ := hStable y
    let t := max S T
    have hx := hS t (le_max_left _ _)
    have hy := hT t (le_max_right _ _)
    have h : clash D c W (round D c W hN t) x := by
      refine ⟨y,hArc,?_⟩
      simpa only [display,hx,hy,C] using hEqual
    have hlt := (round D c W hN t x).isLt
    by_cases hLast : (round D c W hN t x).val + 1 = N
    · exact no_clash_at_last D c W hN hOutdegree hcp hMatch x t hLast h
    · have ha := round_of_clash D c W hN t x h (by omega)
      have hx' := hS (t+1) (by have := le_max_left S T; omega)
      rw [hx,hx'] at ha
      omega

end BorelGraphMission


/- From BorelGraphMission.WordsPrimeBound. -/

/-! The prime and palette bound used for the subquadratic coloring theorem. -/

namespace BorelGraphMission

noncomputable def subquadraticPaletteConstant : ℝ := Real.rpow 28 (3 / 2 : ℝ)

theorem subquadraticPaletteConstant_pos : 0 < subquadraticPaletteConstant :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem exists_prime_palette_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 7 * n ≤ p ^ 2 ∧
      ((p ^ 3 : ℕ) : ℝ) ≤ subquadraticPaletteConstant * Real.rpow (n : ℝ) (3 / 2 : ℝ) := by
  let m := Nat.sqrt (7 * n)
  have hm : 2 ≤ m := Nat.le_sqrt'.2 (by omega)
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · exact (Nat.lt_succ_sqrt' (7 * n)).le.trans
      (Nat.pow_le_pow_left (show m.succ ≤ p from hmp) 2)
  have hpSq : p ^ 2 ≤ 28 * n := calc
    p ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hpm 2
    _ = 4 * m ^ 2 := by ring
    _ ≤ 28 * n := by
      have h := Nat.mul_le_mul_left 4 (Nat.sqrt_le' (7 * n))
      rw [← Nat.mul_assoc] at h
      exact h
  have hpSqReal : (p : ℝ) ^ (2 : ℕ) ≤ 28 * (n : ℝ) := by exact_mod_cast hpSq
  have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) from by norm_num, Real.rpow_natCast, Nat.cast_pow]
    _ = Real.rpow ((p : ℝ) ^ (2 : ℕ)) (3 / 2 : ℝ) := by
      rw [Real.rpow_mul hp₀, show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast]
      rfl
    _ ≤ Real.rpow (28 * (n : ℝ)) (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hp₀ _) hpSqReal (by norm_num)
    _ = subquadraticPaletteConstant * Real.rpow (n : ℝ) (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hn₀

end BorelGraphMission


/- From BorelGraphMission.ColorMain. -/

/-! The subquadratic palette follows from the word bounds and Borel recoloring. -/

namespace BorelGraphMission

universe u

/-- The finite Borel chromatic number of an outdegree-`n` digraph is `O(n^(3/2))`. -/
theorem boundedOutdegreeSubquadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (D : Digraph X),
        D.IsBorel → D.OutdegreeLE n → D.FinitelyColorable →
        ∃ k : ℕ, D.HasColoring k ∧ (k : ℝ) ≤ C * Real.rpow (n : ℝ) (3 / 2 : ℝ) := by
  refine ⟨subquadraticPaletteConstant, subquadraticPaletteConstant_pos, ?_⟩
  intro n hn X _ _ D hD hOut hFin
  obtain ⟨k, hColor⟩ := hFin
  obtain ⟨p, hp, hpOdd, hpSq, hpBound⟩ := exists_prime_palette_bound n hn
  letI : NeZero p := ⟨hp.ne_zero⟩
  let A := ZMod p × ZMod p × ZMod p
  let B := p ^ 2
  let M := runWordLength B k
  have hB : 0 < B := pow_pos hp.pos _
  have hM : 0 < M := Nat.mul_pos hB (pow_pos (show 0 < 4 * B by omega) _)
  have hMatch (i j : Fin k) (hij : i ≠ j) (r : ℕ)
      (h : WeakTargetMatch (expandedWord p k hp.pos i) (expandedWord p k hp.pos j) r) :
      n * r < M * B := by
    have hr : r < 7 * M := expandedWordMatchBound p k hp hpOdd i j hij r h
    calc
      n * r < n * (7 * M) := Nat.mul_lt_mul_of_pos_left hr hn
      _ = M * (7 * n) := by ring
      _ ≤ M * B := Nat.mul_le_mul_left M hpSq
  obtain ⟨c, hcMeas, hcProper⟩ :=
    outgoingWordRecoloring D hD n k (M * B) (Nat.mul_pos hM hB) hOut hColor
      A (expandedWord p k hp.pos) hMatch
  have hCard : Fintype.card A = p ^ 3 := by
    simp [A, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]
  let e : A ≃ Fin (p ^ 3) := Fintype.equivFinOfCardEq hCard
  refine ⟨p ^ 3, ⟨e ∘ c, ?_, ?_⟩, hpBound⟩
  · intro j
    have hFiber : (e ∘ c) ⁻¹' {j} = c ⁻¹' {e.symm j} := by
      ext x
      simp [Equiv.eq_symm_apply]
    rw [hFiber]
    exact hcMeas _
  · intro x y hArc heq
    exact hcProper x y hArc (e.injective heq)

end BorelGraphMission

open BorelGraphMission
universe u v

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (D : Digraph X),
        D.IsBorel → D.OutdegreeLE n → D.FinitelyColorable →
        ∃ k : ℕ, D.HasColoring k ∧ (k : ℝ) ≤ C * Real.rpow (n : ℝ) (3 / 2 : ℝ) :=
  BorelGraphMission.boundedOutdegreeSubquadratic

#print axioms solution
