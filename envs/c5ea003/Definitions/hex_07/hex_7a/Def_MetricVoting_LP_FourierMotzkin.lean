-- Prove2me | Definitions.hex_07.hex_7a.Def_MetricVoting_LP_FourierMotzkin
-- name    : MetricVoting_LP_FourierMotzkin
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:10.744478+00:00
-- url     : https://prove2.me/theorems/077a2df4-12f6-547e-b9d7-ef3246b76ca6
-- title:
--   Certified Fourier--Motzkin elimination over the rationals
-- statement:
--   This file provides an executable rational linear-constraint representation
--   and proves one-step Fourier--Motzkin elimination semantically exact.  The
--   recursive decision procedure below therefore decides feasibility without an
--   external LP solver or oracle.

import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Certified Fourier--Motzkin elimination over the rationals

This file provides an executable rational linear-constraint representation
and proves one-step Fourier--Motzkin elimination semantically exact.  The
recursive decision procedure below therefore decides feasibility without an
external LP solver or oracle.
-/

set_option autoImplicit false

namespace MetricVoting.LP.FourierMotzkin

open scoped BigOperators

/-- A rational inequality `sum_i a_i x_i ≤ b`. -/
structure Constraint (n : ℕ) where
  coeff : Fin n → ℚ
  rhs : ℚ

/-- The left-hand side of a rational linear inequality. -/
def Constraint.eval {n : ℕ} (c : Constraint n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, c.coeff i * x i

/-- Satisfaction of one rational linear inequality. -/
def Constraint.Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℚ) : Prop :=
  c.eval x ≤ c.rhs

/-- A finite rational system is feasible. -/
def Feasible {ι : Type*} {n : ℕ} (s : ι → Constraint n) : Prop :=
  ∃ x : Fin n → ℚ, ∀ i, (s i).Holds x

section Elimination

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Coefficient of the coordinate eliminated in the current round. -/
def headCoeff (c : Constraint (n + 1)) : ℚ := c.coeff 0

/-- Remaining coefficient vector after deleting the leading coordinate. -/
def tailCoeff (c : Constraint (n + 1)) : Fin n → ℚ :=
  fun i ↦ c.coeff i.succ

/-- Contribution from all coordinates except the leading coordinate. -/
def tailEval (c : Constraint (n + 1)) (x : Fin n → ℚ) : ℚ :=
  ∑ i, tailCoeff c i * x i

/-- The value obtained by isolating the leading coordinate. -/
def isolatedBound (c : Constraint (n + 1)) (x : Fin n → ℚ) : ℚ :=
  (c.rhs - tailEval c x) / headCoeff c

theorem eval_cons (c : Constraint (n + 1)) (z : ℚ) (x : Fin n → ℚ) :
    c.eval (Fin.cons z x) = headCoeff c * z + tailEval c x := by
  rw [Constraint.eval, Fin.sum_univ_succ]
  rfl

/-- Indices whose leading coefficient is zero. -/
abbrev ZeroIndex (s : ι → Constraint (n + 1)) :=
  {i : ι // headCoeff (s i) = 0}

/-- Indices giving lower bounds on the leading coordinate. -/
abbrev NegativeIndex (s : ι → Constraint (n + 1)) :=
  {i : ι // headCoeff (s i) < 0}

/-- Indices giving upper bounds on the leading coordinate. -/
abbrev PositiveIndex (s : ι → Constraint (n + 1)) :=
  {i : ι // 0 < headCoeff (s i)}

/-- Output indices of one Fourier--Motzkin round: unchanged zero rows and
all lower/upper pairs. -/
abbrev ElimIndex (s : ι → Constraint (n + 1)) :=
  ZeroIndex s ⊕ (NegativeIndex s × PositiveIndex s)

/-- One certified Fourier--Motzkin elimination round. -/
def eliminate (s : ι → Constraint (n + 1)) : ElimIndex s → Constraint n
  | Sum.inl i =>
      { coeff := tailCoeff (s i.1)
        rhs := (s i.1).rhs }
  | Sum.inr (i, j) =>
      { coeff := fun k ↦
          headCoeff (s j.1) * tailCoeff (s i.1) k -
            headCoeff (s i.1) * tailCoeff (s j.1) k
        rhs := headCoeff (s j.1) * (s i.1).rhs -
          headCoeff (s i.1) * (s j.1).rhs }

theorem eliminate_zero_holds
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ)
    (i : ZeroIndex s)
    (h : (s i.1).Holds (Fin.cons (0 : ℚ) x)) :
    (eliminate s (Sum.inl i)).Holds x := by
  rw [Constraint.Holds, eval_cons, i.2, zero_mul, zero_add] at h
  simpa [Constraint.Holds, Constraint.eval, eliminate, tailEval] using h

theorem eliminate_pair_holds
    (s : ι → Constraint (n + 1)) (z : ℚ) (x : Fin n → ℚ)
    (i : NegativeIndex s) (j : PositiveIndex s)
    (hi : (s i.1).Holds (Fin.cons z x))
    (hj : (s j.1).Holds (Fin.cons z x)) :
    (eliminate s (Sum.inr (i, j))).Holds x := by
  rw [Constraint.Holds, eval_cons] at hi hj
  rw [Constraint.Holds, Constraint.eval]
  simp only [eliminate]
  have heval :
      (∑ k, (headCoeff (s j.1) * tailCoeff (s i.1) k -
          headCoeff (s i.1) * tailCoeff (s j.1) k) * x k) =
        headCoeff (s j.1) * tailEval (s i.1) x -
          headCoeff (s i.1) * tailEval (s j.1) x := by
    unfold tailEval
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heval]
  change headCoeff (s j.1) * tailEval (s i.1) x -
      headCoeff (s i.1) * tailEval (s j.1) x ≤ _
  have hi' := mul_le_mul_of_nonneg_left hi (le_of_lt j.2)
  have hj' := mul_le_mul_of_nonneg_left hj (le_of_lt (neg_pos.mpr i.2))
  nlinarith

theorem eliminate_sound
    (s : ι → Constraint (n + 1))
    (z : ℚ) (x : Fin n → ℚ)
    (h : ∀ i, (s i).Holds (Fin.cons z x)) :
    ∀ q, (eliminate s q).Holds x := by
  intro q
  rcases q with i | ⟨i, j⟩
  · have hi := h i.1
    rw [Constraint.Holds, eval_cons, i.2, zero_mul, zero_add] at hi
    simpa [Constraint.Holds, Constraint.eval, eliminate, tailEval] using hi
  · exact eliminate_pair_holds s z x i j (h i.1) (h j.1)

theorem lower_le_upper_of_eliminate
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ)
    (h : ∀ q, (eliminate s q).Holds x)
    (i : NegativeIndex s) (j : PositiveIndex s) :
    isolatedBound (s i.1) x ≤ isolatedBound (s j.1) x := by
  have hp := h (Sum.inr (i, j))
  rw [Constraint.Holds, Constraint.eval] at hp
  simp only [eliminate] at hp
  have heval :
      (∑ k, (headCoeff (s j.1) * tailCoeff (s i.1) k -
          headCoeff (s i.1) * tailCoeff (s j.1) k) * x k) =
        headCoeff (s j.1) * tailEval (s i.1) x -
          headCoeff (s i.1) * tailEval (s j.1) x := by
    unfold tailEval
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heval] at hp
  change headCoeff (s j.1) * tailEval (s i.1) x -
      headCoeff (s i.1) * tailEval (s j.1) x ≤
        headCoeff (s j.1) * (s i.1).rhs -
          headCoeff (s i.1) * (s j.1).rhs at hp
  rw [isolatedBound]
  apply (div_le_iff_of_neg i.2).2
  have hcross :
      headCoeff (s i.1) *
          ((s j.1).rhs - tailEval (s j.1) x) ≤
        headCoeff (s j.1) *
          ((s i.1).rhs - tailEval (s i.1) x) := by
    nlinarith
  calc
    ((s j.1).rhs - tailEval (s j.1) x) / headCoeff (s j.1) *
        headCoeff (s i.1) =
      (headCoeff (s i.1) *
          ((s j.1).rhs - tailEval (s j.1) x)) /
        headCoeff (s j.1) := by ring
    _ ≤ (s i.1).rhs - tailEval (s i.1) x :=
      (div_le_iff₀ j.2).2 (by simpa [mul_comm] using hcross)

private def lowerValues
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ) : Finset ℚ :=
  Finset.univ.image fun i : NegativeIndex s ↦ isolatedBound (s i.1) x

private def upperValues
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ) : Finset ℚ :=
  Finset.univ.image fun i : PositiveIndex s ↦ isolatedBound (s i.1) x

theorem lower_mem_lowerValues
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ)
    (i : NegativeIndex s) :
    isolatedBound (s i.1) x ∈ lowerValues s x := by
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem upper_mem_upperValues
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ)
    (i : PositiveIndex s) :
    isolatedBound (s i.1) x ∈ upperValues s x := by
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem holds_of_lower_le
    (c : Constraint (n + 1)) (x : Fin n → ℚ) (z : ℚ)
    (hc : headCoeff c < 0) (hz : isolatedBound c x ≤ z) :
    c.Holds (Fin.cons z x) := by
  rw [Constraint.Holds, eval_cons]
  rw [isolatedBound] at hz
  have hz' := (div_le_iff_of_neg hc).1 hz
  nlinarith

theorem holds_of_le_upper
    (c : Constraint (n + 1)) (x : Fin n → ℚ) (z : ℚ)
    (hc : 0 < headCoeff c) (hz : z ≤ isolatedBound c x) :
    c.Holds (Fin.cons z x) := by
  rw [Constraint.Holds, eval_cons]
  rw [isolatedBound] at hz
  have hz' := (le_div_iff₀ hc).1 hz
  nlinarith

/-- Completeness of one elimination round.  A witness for the eliminated
coordinate is constructed from the greatest lower bound when one exists,
otherwise from the least upper bound when one exists, and otherwise as zero. -/
theorem eliminate_complete
    (s : ι → Constraint (n + 1)) (x : Fin n → ℚ)
    (h : ∀ q, (eliminate s q).Holds x) :
    ∃ z : ℚ, ∀ i, (s i).Holds (Fin.cons z x) := by
  classical
  by_cases hn : Nonempty (NegativeIndex s)
  · have hLower : (lowerValues s x).Nonempty := by
      obtain ⟨i⟩ := hn
      exact ⟨isolatedBound (s i.1) x, lower_mem_lowerValues s x i⟩
    let z := (lowerValues s x).max' hLower
    refine ⟨z, ?_⟩
    intro i
    rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
    · exact holds_of_lower_le (s i) x z hneg
        (Finset.le_max' (lowerValues s x) _
          (lower_mem_lowerValues s x ⟨i, hneg⟩))
    · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
      rw [Constraint.Holds, Constraint.eval] at hz
      simp only [eliminate] at hz
      rw [Constraint.Holds, eval_cons, hzero, zero_mul, zero_add]
      simpa [tailEval] using hz
    · apply holds_of_le_upper (s i) x z hpos
      apply (Finset.max'_le_iff (lowerValues s x) hLower).2
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
      exact lower_le_upper_of_eliminate s x h j ⟨i, hpos⟩
  · by_cases hp : Nonempty (PositiveIndex s)
    · have hUpper : (upperValues s x).Nonempty := by
        obtain ⟨i⟩ := hp
        exact ⟨isolatedBound (s i.1) x, upper_mem_upperValues s x i⟩
      let z := (upperValues s x).min' hUpper
      refine ⟨z, ?_⟩
      intro i
      rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
      · exact (hn ⟨⟨i, hneg⟩⟩).elim
      · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
        rw [Constraint.Holds, Constraint.eval] at hz
        simp only [eliminate] at hz
        rw [Constraint.Holds, eval_cons, hzero, zero_mul, zero_add]
        simpa [tailEval] using hz
      · exact holds_of_le_upper (s i) x z hpos
          (Finset.min'_le (upperValues s x) _
            (upper_mem_upperValues s x ⟨i, hpos⟩))
    · refine ⟨0, ?_⟩
      intro i
      rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
      · exact (hn ⟨⟨i, hneg⟩⟩).elim
      · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
        rw [Constraint.Holds, Constraint.eval] at hz
        simp only [eliminate] at hz
        rw [Constraint.Holds, eval_cons, hzero, zero_mul, zero_add]
        simpa [tailEval] using hz
      · exact (hp ⟨⟨i, hpos⟩⟩).elim

/-- One Fourier--Motzkin round preserves and reflects feasibility. -/
theorem feasible_eliminate_iff (s : ι → Constraint (n + 1)) :
    Feasible (eliminate s) ↔ Feasible s := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := eliminate_complete s x hx
    exact ⟨Fin.cons z x, hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i ↦ x i.succ, ?_⟩
    have hx' : x = Fin.cons (x 0) (fun i ↦ x i.succ) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · rfl
    intro q
    apply eliminate_sound s (x 0) (fun i ↦ x i.succ)
    intro i
    simpa only [← hx'] using hx i

end Elimination

section Decision

/-- Executable feasibility test obtained by repeated Fourier--Motzkin
elimination. -/
def decideFeasible : (n : ℕ) → {ι : Type*} → [Fintype ι] →
    (ι → Constraint n) → Bool
  | 0, ι, _, s => decide (∀ i : ι, (0 : ℚ) ≤ (s i).rhs)
  | n + 1, ι, _, s => decideFeasible n (eliminate s)
termination_by n => n

theorem feasible_zero_iff {ι : Type*} [Fintype ι]
    (s : ι → Constraint 0) :
    Feasible s ↔ ∀ i, (0 : ℚ) ≤ (s i).rhs := by
  constructor
  · rintro ⟨x, hx⟩ i
    simpa [Constraint.Holds, Constraint.eval] using hx i
  · intro h
    refine ⟨Fin.elim0, ?_⟩
    intro i
    simpa [Constraint.Holds, Constraint.eval] using h i

/-- Soundness and completeness of the executable rational feasibility
checker. -/
theorem decideFeasible_eq_true_iff :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (s : ι → Constraint n),
      decideFeasible n s = true ↔ Feasible s
  | 0, ι, _, s => by
      rw [decideFeasible, decide_eq_true_eq, feasible_zero_iff]
  | n + 1, ι, _, s => by
      rw [decideFeasible, decideFeasible_eq_true_iff n (eliminate s),
        feasible_eliminate_iff]
termination_by n => n

end Decision

end MetricVoting.LP.FourierMotzkin


