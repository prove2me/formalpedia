-- Prove2me | solution 1 for Nonadditivity.OneShot.flagged_linear_code_maximal_error
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-04T22:46:55.175582+00:00
-- url     : https://prove2.me/submissions/a656b925-8d82-4800-a9e2-f28531861b2b

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Finite linear codes for additive noise whose compatible set is
announced to the receiver. Translation invariance gives a maximal-error
bound for a single matrix chosen by averaging. -/

noncomputable section
open scoped BigOperators Matrix
namespace Nonadditivity.OneShot

abbrev Word (p m : ℕ) := Fin m → ZMod p
abbrev Generator (p m j : ℕ) := Matrix (Fin m) (Fin j) (ZMod p)

variable {p m j : ℕ} [Fact p.Prime]

/-- Return the unique compatible message, or declare an erasure. -/
def decode (S : Finset (Word p m)) (G : Generator p m j) (a : Word p m) :
    Option (Word p j) := by
  classical
  exact if h : ∃ u, a - G *ᵥ u ∈ S ∧ ∀ v, a - G *ᵥ v ∈ S → v = u
    then some h.choose else none

private theorem decode_eq_iff (S : Finset (Word p m)) (G : Generator p m j)
    (a : Word p m) (u : Word p j) :
    decode S G a = some u ↔ a - G *ᵥ u ∈ S ∧ ∀ v, a - G *ᵥ v ∈ S → v = u := by
  classical
  unfold decode
  split_ifs with h
  · constructor
    · intro e
      simpa [Option.some.inj e] using h.choose_spec
    · intro hu
      exact congrArg some (hu.2 _ h.choose_spec.1)
  · simp only [false_iff]
    exact fun hu => h ⟨u, hu⟩

private def tie (S : Finset (Word p m)) (G : Generator p m j) (z : Word p m) : ℝ := by
  classical
  exact if ∃ v : Word p j, v ≠ 0 ∧ z - G *ᵥ v ∈ S then 1 else 0

/-- The error event depends only on the noise and the generator matrix. -/
private theorem error_eq_tie (S : Finset (Word p m)) (G : Generator p m j)
    (u : Word p j) (z : Word p m) (hz : z ∈ S) :
    (if decode S G (G *ᵥ u + z) = some u then (0 : ℝ) else 1) = tie S G z := by
  classical
  have unique : decode S G (G *ᵥ u + z) = some u ↔
      ¬ ∃ v : Word p j, v ≠ 0 ∧ z - G *ᵥ v ∈ S := by
    rw [decode_eq_iff]
    constructor
    · rintro ⟨_, h⟩ ⟨v, hv, hmem⟩
      have e := h (u + v) (by simpa [Matrix.mulVec_add] using hmem)
      exact hv (add_left_cancel (e.trans (add_zero u).symm))
    · intro h
      refine ⟨by simpa using hz, ?_⟩
      intro v hm
      by_contra hv
      apply h
      refine ⟨v - u, sub_ne_zero.mpr hv, ?_⟩
      convert hm using 1
      rw [Matrix.mulVec_sub]
      abel
  simp only [unique, tie]
  split_ifs <;> simp_all

private def mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

private theorem mean_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    mean (fun _ : X => c) = c := by
  simp [mean, Fintype.card_ne_zero]

private theorem mean_perm {X : Type*} [Fintype X] (e : Equiv.Perm X) (f : X → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [Equiv.sum_comp e f]

private theorem mean_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

private theorem mean_mono {X : Type*} [Fintype X] {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

private theorem mean_sum {X Y : Type*} [Fintype X] (s : Finset Y) (f : X → Y → ℝ) :
    mean (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, mean (fun x => f x y) := by
  unfold mean
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem mean_mul {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  simp only [mean, ← Finset.mul_sum]
  ring

/-- Evaluation of a uniform generator matrix at a nonzero word is uniform. -/
private theorem mean_mulVec (v : Word p j) (hv : v ≠ 0) (f : Word p m → ℝ) :
    mean (fun G : Generator p m j => f (G *ᵥ v)) = mean f := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have shift (w : Word p m) :
      mean (fun G : Generator p m j => f (G *ᵥ v + w)) =
      mean (fun G : Generator p m j => f (G *ᵥ v)) := by
    let R : Generator p m j := Matrix.of (fun i l => if l = c then w i / v c else 0)
    have eval : R *ᵥ v = w := by
      ext i
      change (∑ l, (if l = c then w i / v c else 0) * v l) = w i
      simp [ite_mul, hc]
    simpa [R, Matrix.add_mulVec, eval] using
      (mean_perm (Equiv.addRight R) (fun G : Generator p m j => f (G *ᵥ v)))
  calc
    _ = mean (fun w : Word p m => mean (fun G : Generator p m j => f (G *ᵥ v + w))) := by
      simp only [shift, mean_const]
    _ = mean (fun G : Generator p m j => mean (fun w : Word p m => f (G *ᵥ v + w))) :=
      mean_comm _
    _ = mean f := by
      have h (G : Generator p m j) := mean_perm (Equiv.addLeft (G *ᵥ v)) f
      simp_rw [show ∀ G : Generator p m j, mean (fun w => f (G *ᵥ v + w)) = mean f from h,
        mean_const]

private theorem mean_compatible (S : Finset (Word p m)) (z : Word p m)
    (v : Word p j) (hv : v ≠ 0) :
    mean (fun G : Generator p m j => if z - G *ᵥ v ∈ S then (1 : ℝ) else 0) =
      (S.card : ℝ) / (p : ℝ)^m := by
  classical
  let f : Word p m → ℝ := fun w => if w ∈ S then 1 else 0
  calc
    _ = mean (fun w : Word p m => f (z - w)) := mean_mulVec v hv _
    _ = mean f := mean_perm (Equiv.subLeft z) f
    _ = _ := by
      simp [mean, f, Word, div_eq_inv_mul]

private theorem mean_tie_le (S : Finset (Word p m)) (z : Word p m) :
    mean (fun G : Generator p m j => tie S G z) ≤
      min 1 ((((p ^ j - 1 : ℕ) : ℝ) * S.card) / (p : ℝ)^m) := by
  classical
  apply le_min
  · rw [← mean_const (X := Generator p m j) 1]
    apply mean_mono
    intro G
    unfold tie
    split <;> norm_num
  let competitors := (Finset.univ : Finset (Word p j)).erase 0
  let hit := fun (G : Generator p m j) (v : Word p j) =>
    if z - G *ᵥ v ∈ S then (1 : ℝ) else 0
  have hhit (G v) : 0 ≤ hit G v := by dsimp [hit]; split <;> norm_num
  have union_bound (G : Generator p m j) : tie S G z ≤ ∑ v ∈ competitors, hit G v := by
    unfold tie
    split_ifs with h
    · obtain ⟨v, hv, hz⟩ := h
      calc
        (1 : ℝ) = hit G v := (if_pos hz).symm
        _ ≤ ∑ w ∈ competitors, hit G w :=
          Finset.single_le_sum (fun w _ => hhit G w) (by simp [competitors, hv])
    · exact Finset.sum_nonneg (fun v _ => hhit G v)
  calc
    _ ≤ mean (fun G => ∑ v ∈ competitors, hit G v) := mean_mono union_bound
    _ = ∑ v ∈ competitors, mean (fun G => hit G v) := mean_sum _ _
    _ = ∑ _v ∈ competitors, (S.card : ℝ) / (p : ℝ)^m := by
      apply Finset.sum_congr rfl
      intro v hv
      exact mean_compatible S z v (Finset.mem_erase.mp hv).1
    _ = _ := by simp [competitors, Word, mul_div_assoc]

/-- Error probability when the flags and additive noise have joint weight
`mass` and each flag announces its compatible noise set. -/
def error {F : Type*} [Fintype F] (S : F → Finset (Word p m))
    (mass : F → Word p m → ℝ) (G : Generator p m j) (u : Word p j) : ℝ :=
  ∑ f, ∑ z, mass f z * (if decode (S f) G (G *ᵥ u + z) = some u then 0 else 1)

/-- A single linear code satisfies the clipped union bound for every
message. No independence among the noise coordinates or flags is required. -/
theorem exists_linear_code {F : Type*} [Fintype F] (S : F → Finset (Word p m))
    (mass : F → Word p m → ℝ) (nonneg : ∀ f z, 0 ≤ mass f z)
    (supported : ∀ f z, z ∉ S f → mass f z = 0) :
    ∃ G : Generator p m j, ∀ u : Word p j, error S mass G u ≤
      ∑ f, (∑ z, mass f z) * min 1 ((((p ^ j - 1 : ℕ) : ℝ) * (S f).card) / (p : ℝ)^m) := by
  classical
  let failure := fun G : Generator p m j => ∑ f, ∑ z, mass f z * tie (S f) G z
  have invariant (G : Generator p m j) (u : Word p j) : error S mass G u = failure G := by
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z ∈ S f
    · rw [error_eq_tie _ _ _ _ hz]
    · simp [supported f z hz]
  let clipped := fun f => min 1 ((((p ^ j - 1 : ℕ) : ℝ) * (S f).card) / (p : ℝ)^m)
  have average : mean failure ≤ ∑ f, (∑ z, mass f z) * clipped f := by
    unfold failure
    rw [mean_sum]
    apply Finset.sum_le_sum
    intro f _
    rw [mean_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_left (mean_tie_le (j := j) _ _) (nonneg f z)
  obtain ⟨G, _, hG⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := failure) (g := fun _ => mean failure) Finset.univ_nonempty (by
      simp [mean, nsmul_eq_mul, Fintype.card_ne_zero])
  exact ⟨G, fun u => (invariant G u).le.trans (hG.trans average)⟩

end Nonadditivity.OneShot

theorem solution {p m j : ℕ} [Fact p.Prime] {F : Type*} [Fintype F]
    (S : F → Finset (Fin m → ZMod p)) (mass : F → (Fin m → ZMod p) → ℝ)
    (nonneg : ∀ f z, 0 ≤ mass f z) (supported : ∀ f z, z ∉ S f → mass f z = 0) :
    ∃ G : Matrix (Fin m) (Fin j) (ZMod p),
    ∃ dec : F → (Fin m → ZMod p) → Option (Fin j → ZMod p), ∀ u,
      (∑ f, ∑ z, mass f z * (if dec f (G *ᵥ u + z) = some u then 0 else 1)) ≤
      ∑ f, (∑ z, mass f z) * min 1 ((((p ^ j - 1 : ℕ) : ℝ) * (S f).card) / (p : ℝ)^m) := by
  obtain ⟨G, hG⟩ := Nonadditivity.OneShot.exists_linear_code (j := j) S mass nonneg supported
  exact ⟨G, fun f => Nonadditivity.OneShot.decode (S f) G, hG⟩
