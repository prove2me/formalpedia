-- Prove2me | Definitions.hex_0a.hex_c0.Def_MetricVoting_LP_RealOptimization
-- name    : MetricVoting_LP_RealOptimization
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:46:16.68521+00:00
-- url     : https://prove2.me/theorems/0ac00399-ee6d-5d22-9be0-c9108535c458
-- title:
--   Real semantics of rational Fourier--Motzkin optimization
-- statement:
--   The programs in `prop:lp-computation` have rational coefficients but real
--   distance variables.  This file interprets rational constraint rows over an
--   arbitrary linear ordered field, proves Fourier--Motzkin elimination exact in
--   that interpretation, and specializes the result to show that the exact
--   rational optimizer also computes the real optimum.

import Definitions.hex_6e.hex_a1.Def_MetricVoting_LP_Optimization

/-!
# Real semantics of rational Fourier--Motzkin optimization

The programs in `prop:lp-computation` have rational coefficients but real
distance variables.  This file interprets rational constraint rows over an
arbitrary linear ordered field, proves Fourier--Motzkin elimination exact in
that interpretation, and specializes the result to show that the exact
rational optimizer also computes the real optimum.
-/

set_option autoImplicit false

namespace MetricVoting.LP.RealOptimization

open scoped BigOperators
open FourierMotzkin Certificates Optimization

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Evaluation of a rational row at a point over a linear ordered field. -/
def evalAs {n : ℕ} (c : Constraint n) (x : Fin n → R) : R :=
  ∑ i, (c.coeff i : R) * x i

/-- Satisfaction of a rational row in a linear ordered field. -/
def HoldsAs {n : ℕ} (c : Constraint n) (x : Fin n → R) : Prop :=
  evalAs c x ≤ (c.rhs : R)

/-- Feasibility of a rational finite system over a linear ordered field. -/
def FeasibleAs {n : ℕ} (s : FiniteSystem n) : Prop :=
  ∃ x : Fin n → R, ∀ i, HoldsAs (s.row i) x

def tailEvalAs {n : ℕ} (c : Constraint (n + 1)) (x : Fin n → R) : R :=
  ∑ i, (tailCoeff c i : R) * x i

def isolatedBoundAs {n : ℕ} (c : Constraint (n + 1))
    (x : Fin n → R) : R :=
  ((c.rhs : R) - tailEvalAs c x) / (headCoeff c : R)

theorem evalAs_cons {n : ℕ} (c : Constraint (n + 1))
    (z : R) (x : Fin n → R) :
    evalAs c (Fin.cons z x) =
      (headCoeff c : R) * z + tailEvalAs c x := by
  rw [evalAs, Fin.sum_univ_succ]
  rfl

theorem eliminate_pair_holdsAs {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (z : R) (x : Fin n → R)
    (i : NegativeIndex s) (j : PositiveIndex s)
    (hi : HoldsAs (s i.1) (Fin.cons z x))
    (hj : HoldsAs (s j.1) (Fin.cons z x)) :
    HoldsAs (FourierMotzkin.eliminate s (Sum.inr (i, j))) x := by
  rw [HoldsAs, evalAs_cons] at hi hj
  rw [HoldsAs, evalAs]
  simp only [FourierMotzkin.eliminate]
  have hiCoeff : (headCoeff (s i.1) : R) < 0 := by exact_mod_cast i.2
  have hjCoeff : 0 < (headCoeff (s j.1) : R) := by exact_mod_cast j.2
  have heval :
      (∑ k, ((headCoeff (s j.1) * tailCoeff (s i.1) k -
          headCoeff (s i.1) * tailCoeff (s j.1) k : ℚ) : R) * x k) =
        (headCoeff (s j.1) : R) * tailEvalAs (s i.1) x -
          (headCoeff (s i.1) : R) * tailEvalAs (s j.1) x := by
    unfold tailEvalAs
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heval]
  push_cast
  have hi' := mul_le_mul_of_nonneg_left hi (le_of_lt hjCoeff)
  have hj' := mul_le_mul_of_nonneg_left hj (le_of_lt (neg_pos.mpr hiCoeff))
  nlinarith

theorem eliminate_soundAs {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (z : R) (x : Fin n → R)
    (h : ∀ i, HoldsAs (s i) (Fin.cons z x)) :
    ∀ q, HoldsAs (FourierMotzkin.eliminate s q) x := by
  intro q
  rcases q with i | ⟨i, j⟩
  · have hi := h i.1
    rw [HoldsAs, evalAs_cons] at hi
    have hzero : (headCoeff (s i.1) : R) = 0 := by exact_mod_cast i.2
    rw [hzero, zero_mul, zero_add] at hi
    simpa [HoldsAs, evalAs, FourierMotzkin.eliminate, tailEvalAs] using hi
  · exact eliminate_pair_holdsAs s z x i j (h i.1) (h j.1)

theorem lower_le_upper_of_eliminateAs
    {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (x : Fin n → R)
    (h : ∀ q, HoldsAs (FourierMotzkin.eliminate s q) x)
    (i : NegativeIndex s) (j : PositiveIndex s) :
    isolatedBoundAs (s i.1) x ≤ isolatedBoundAs (s j.1) x := by
  have hp := h (Sum.inr (i, j))
  rw [HoldsAs, evalAs] at hp
  simp only [FourierMotzkin.eliminate] at hp
  have hiCoeff : (headCoeff (s i.1) : R) < 0 := by exact_mod_cast i.2
  have hjCoeff : 0 < (headCoeff (s j.1) : R) := by exact_mod_cast j.2
  have heval :
      (∑ k, ((headCoeff (s j.1) * tailCoeff (s i.1) k -
          headCoeff (s i.1) * tailCoeff (s j.1) k : ℚ) : R) * x k) =
        (headCoeff (s j.1) : R) * tailEvalAs (s i.1) x -
          (headCoeff (s i.1) : R) * tailEvalAs (s j.1) x := by
    unfold tailEvalAs
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heval] at hp
  push_cast at hp
  rw [isolatedBoundAs]
  apply (div_le_iff_of_neg hiCoeff).2
  have hcross :
      (headCoeff (s i.1) : R) *
          ((s j.1).rhs - tailEvalAs (s j.1) x) ≤
        (headCoeff (s j.1) : R) *
          ((s i.1).rhs - tailEvalAs (s i.1) x) := by
    push_cast
    nlinarith
  calc
    (((s j.1).rhs : R) - tailEvalAs (s j.1) x) /
          (headCoeff (s j.1) : R) * (headCoeff (s i.1) : R) =
        ((headCoeff (s i.1) : R) *
          ((s j.1).rhs - tailEvalAs (s j.1) x)) /
            (headCoeff (s j.1) : R) := by push_cast; ring
    _ ≤ (s i.1).rhs - tailEvalAs (s i.1) x := by
      push_cast
      exact (div_le_iff₀ hjCoeff).2 (by simpa [mul_comm] using hcross)

private def lowerValuesAs {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (x : Fin n → R) : Finset R :=
  Finset.univ.image fun i : NegativeIndex s ↦ isolatedBoundAs (s i.1) x

private def upperValuesAs {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (x : Fin n → R) : Finset R :=
  Finset.univ.image fun i : PositiveIndex s ↦ isolatedBoundAs (s i.1) x

theorem holdsAs_of_lower_le {n : ℕ} (c : Constraint (n + 1))
    (x : Fin n → R) (z : R)
    (hc : (headCoeff c : R) < 0) (hz : isolatedBoundAs c x ≤ z) :
    HoldsAs c (Fin.cons z x) := by
  rw [HoldsAs, evalAs_cons]
  rw [isolatedBoundAs] at hz
  have hz' := (div_le_iff_of_neg hc).1 hz
  push_cast at hz' ⊢
  nlinarith

theorem holdsAs_of_le_upper {n : ℕ} (c : Constraint (n + 1))
    (x : Fin n → R) (z : R)
    (hc : 0 < (headCoeff c : R)) (hz : z ≤ isolatedBoundAs c x) :
    HoldsAs c (Fin.cons z x) := by
  rw [HoldsAs, evalAs_cons]
  rw [isolatedBoundAs] at hz
  have hz' := (le_div_iff₀ hc).1 hz
  push_cast at hz' ⊢
  nlinarith

theorem eliminate_completeAs {n : ℕ} {iota : Type*} [Fintype iota]
    (s : iota → Constraint (n + 1)) (x : Fin n → R)
    (h : ∀ q, HoldsAs (FourierMotzkin.eliminate s q) x) :
    ∃ z : R, ∀ i, HoldsAs (s i) (Fin.cons z x) := by
  classical
  by_cases hn : Nonempty (NegativeIndex s)
  · have hLower : (lowerValuesAs s x).Nonempty := by
      obtain ⟨i⟩ := hn
      exact ⟨isolatedBoundAs (s i.1) x,
        Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    let z := (lowerValuesAs s x).max' hLower
    refine ⟨z, ?_⟩
    intro i
    rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
    · apply holdsAs_of_lower_le (s i) x z (by exact_mod_cast hneg)
      exact Finset.le_max' (lowerValuesAs s x) _
        (Finset.mem_image.2 ⟨⟨i, hneg⟩, Finset.mem_univ _, rfl⟩)
    · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
      rw [HoldsAs, evalAs] at hz
      simp only [FourierMotzkin.eliminate] at hz
      rw [HoldsAs, evalAs_cons]
      have hzeroR : (headCoeff (s i) : R) = 0 := by exact_mod_cast hzero
      rw [hzeroR, zero_mul, zero_add]
      simpa [tailEvalAs, evalAs] using hz
    · apply holdsAs_of_le_upper (s i) x z (by exact_mod_cast hpos)
      apply (Finset.max'_le_iff (lowerValuesAs s x) hLower).2
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
      exact lower_le_upper_of_eliminateAs s x h j ⟨i, hpos⟩
  · by_cases hp : Nonempty (PositiveIndex s)
    · have hUpper : (upperValuesAs s x).Nonempty := by
        obtain ⟨i⟩ := hp
        exact ⟨isolatedBoundAs (s i.1) x,
          Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
      let z := (upperValuesAs s x).min' hUpper
      refine ⟨z, ?_⟩
      intro i
      rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
      · exact (hn ⟨⟨i, hneg⟩⟩).elim
      · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
        rw [HoldsAs, evalAs] at hz
        simp only [FourierMotzkin.eliminate] at hz
        rw [HoldsAs, evalAs_cons]
        have hzeroR : (headCoeff (s i) : R) = 0 := by exact_mod_cast hzero
        rw [hzeroR, zero_mul, zero_add]
        simpa [tailEvalAs, evalAs] using hz
      · apply holdsAs_of_le_upper (s i) x z (by exact_mod_cast hpos)
        exact Finset.min'_le (upperValuesAs s x) _
          (Finset.mem_image.2 ⟨⟨i, hpos⟩, Finset.mem_univ _, rfl⟩)
    · refine ⟨0, ?_⟩
      intro i
      rcases lt_trichotomy (headCoeff (s i)) 0 with hneg | hzero | hpos
      · exact (hn ⟨⟨i, hneg⟩⟩).elim
      · have hz := h (Sum.inl (⟨i, hzero⟩ : ZeroIndex s))
        rw [HoldsAs, evalAs] at hz
        simp only [FourierMotzkin.eliminate] at hz
        rw [HoldsAs, evalAs_cons]
        have hzeroR : (headCoeff (s i) : R) = 0 := by exact_mod_cast hzero
        rw [hzeroR, zero_mul, zero_add]
        simpa [tailEvalAs, evalAs] using hz
      · exact (hp ⟨⟨i, hpos⟩⟩).elim

theorem feasibleAs_eliminate_iff {n : ℕ} (s : FiniteSystem (n + 1)) :
    FeasibleAs (R := R) s.eliminate ↔ FeasibleAs (R := R) s := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := eliminate_completeAs s.row x hx
    exact ⟨Fin.cons z x, hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i ↦ x i.succ, ?_⟩
    intro q
    apply eliminate_soundAs s.row (x 0) (fun i ↦ x i.succ)
    intro i
    have hxform : x = Fin.cons (x 0) (fun j ↦ x j.succ) := by
      exact (Fin.cons_self_tail x).symm
    simpa only [← hxform] using hx i

/-- A rational system has a real solution exactly when it has a rational
solution.  This is the finite linear separation bridge needed by the metric
programs. -/
theorem realFeasible_iff_rationalFeasible :
    ∀ {n : ℕ} (s : FiniteSystem n),
      FeasibleAs (R := ℝ) s ↔ s.Feasible
  | 0, s => by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨Fin.elim0, ?_⟩
        intro i
        have hi := hx i
        simp [HoldsAs, evalAs] at hi
        simpa [Constraint.Holds, Constraint.eval] using hi
      · rintro ⟨x, hx⟩
        refine ⟨Fin.elim0, ?_⟩
        intro i
        have hi := hx i
        simp [Constraint.Holds, Constraint.eval] at hi
        simpa [HoldsAs, evalAs] using hi
  | n + 1, s => by
      calc
        FeasibleAs (R := ℝ) s ↔ FeasibleAs (R := ℝ) s.eliminate :=
          (feasibleAs_eliminate_iff (R := ℝ) s).symm
        _ ↔ s.eliminate.Feasible := realFeasible_iff_rationalFeasible s.eliminate
        _ ↔ s.Feasible := FiniteSystem.feasible_eliminate_iff s

/-- Objective value of rational coefficients at a real point. -/
def realObjectiveValue {n : ℕ} (objective : Fin n → ℚ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, (objective i : ℝ) * x i

/-- Real unboundedness of a rational objective and rational constraint
system. -/
def RealUnboundedAbove {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) : Prop :=
  ∀ M : ℝ, ∃ x : Fin n → ℝ,
    (∀ i, HoldsAs (s.row i) x) ∧ M ≤ realObjectiveValue objective x

/-- Real semantic meaning of every exact rational solver result. -/
theorem solve_spec_real {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) :
    match solve s objective with
    | .infeasible => ¬ FeasibleAs (R := ℝ) s
    | .unbounded => RealUnboundedAbove s objective
    | .optimal q =>
        (∃ x : Fin n → ℝ,
          (∀ i, HoldsAs (s.row i) x) ∧
            realObjectiveValue objective x = (q : ℝ)) ∧
        ∀ x : Fin n → ℝ,
          (∀ i, HoldsAs (s.row i) x) →
            realObjectiveValue objective x ≤ (q : ℝ) := by
  have hrat := solve_spec s objective
  cases hsolve : solve s objective with
  | infeasible =>
      rw [hsolve] at hrat
      simp only at hrat ⊢
      intro hreal
      exact hrat ((realFeasible_iff_rationalFeasible s).1 hreal)
  | unbounded =>
      rw [hsolve] at hrat
      simp only at hrat ⊢
      intro M
      obtain ⟨N : ℕ, hN⟩ := exists_nat_ge M
      obtain ⟨x, hx, hobj⟩ := hrat N
      let xr : Fin n → ℝ := fun i ↦ x i
      refine ⟨xr, ?_, ?_⟩
      · intro i
        have hi := hx i
        rw [Constraint.Holds, Constraint.eval] at hi
        rw [HoldsAs, evalAs]
        dsimp [xr]
        exact_mod_cast hi
      · have hcast : (objectiveValue objective x : ℝ) =
            realObjectiveValue objective xr := by
          simp [objectiveValue, realObjectiveValue, xr]
        rw [← hcast]
        exact hN.trans (by exact_mod_cast hobj)
  | optimal q =>
      rw [hsolve] at hrat
      simp only at hrat ⊢
      rcases hrat with ⟨⟨x, hx, hobj⟩, hupper⟩
      let xr : Fin n → ℝ := fun i ↦ x i
      constructor
      · refine ⟨xr, ?_, ?_⟩
        · intro i
          have hi := hx i
          rw [Constraint.Holds, Constraint.eval] at hi
          rw [HoldsAs, evalAs]
          dsimp [xr]
          exact_mod_cast hi
        · have hcast : (objectiveValue objective x : ℝ) =
              realObjectiveValue objective xr := by
            simp [objectiveValue, realObjectiveValue, xr]
          rw [← hcast]
          exact_mod_cast hobj
      · intro y hy
        -- Add a fresh inequality `q < objective(y)` and use rational-real
        -- feasibility transfer to contradict the rational upper bound.
        by_contra hnot
        have hlt : (q : ℝ) < realObjectiveValue objective y := lt_of_not_ge hnot
        let gap : ℝ := (realObjectiveValue objective y - q) / 2
        have hgap : 0 < gap := by dsimp [gap]; linarith
        obtain ⟨r : ℚ, hr0, hrgap⟩ := exists_pos_rat_lt hgap
        let augmented : FiniteSystem n :=
          { Index := s.Index ⊕ Unit
            indexFintype := inferInstance
            indexDecidableEq := inferInstance
            row := fun i ↦ match i with
              | Sum.inl j => s.row j
              | Sum.inr _ =>
                  { coeff := fun k ↦ -objective k
                    rhs := -(q + r) } }
        have haugReal : FeasibleAs (R := ℝ) augmented := by
          refine ⟨y, ?_⟩
          intro i
          rcases i with i | u
          · exact hy i
          · cases u
            rw [HoldsAs, evalAs]
            simp only [augmented]
            push_cast
            have hsum : (∑ i, -(objective i : ℝ) * y i) =
                -realObjectiveValue objective y := by
              simp [realObjectiveValue]
            rw [hsum]
            have hrle : (r : ℝ) < gap := by exact_mod_cast hrgap
            dsimp [gap] at hrle
            linarith
        have haugRat : augmented.Feasible :=
          (realFeasible_iff_rationalFeasible augmented).1 haugReal
        rcases haugRat with ⟨z, hz⟩
        have hzbase : ∀ i, (s.row i).Holds z := fun i ↦ hz (Sum.inl i)
        have hzobj := hz (Sum.inr ())
        have hqplus : q + r ≤ objectiveValue objective z := by
          rw [Constraint.Holds, Constraint.eval] at hzobj
          simp only [augmented] at hzobj
          change (∑ i, -objective i * z i) ≤ -(q + r) at hzobj
          have hsum : (∑ i, -objective i * z i) =
              -objectiveValue objective z := by
            simp [objectiveValue]
          rw [hsum] at hzobj
          linarith
        have := hupper z hzbase
        linarith

end MetricVoting.LP.RealOptimization


