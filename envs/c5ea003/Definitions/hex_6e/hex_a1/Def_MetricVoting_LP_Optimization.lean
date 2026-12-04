-- Prove2me | Definitions.hex_6e.hex_a1.Def_MetricVoting_LP_Optimization
-- name    : MetricVoting_LP_Optimization
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:48.385553+00:00
-- url     : https://prove2.me/theorems/6ea10416-ab50-576d-a180-cdc8e02f434d
-- title:
--   Exact optimization of finite rational linear programs
-- statement:
--   Fourier--Motzkin elimination already decides feasibility.  This module adds
--   one objective coordinate, eliminates all primal coordinates, and reads the
--   resulting one-dimensional projection.  The resulting procedure distinguishes
--   infeasibility, unboundedness, and an attained rational optimum.  Its
--   correctness is proved from the exact one-step elimination theorem, so no
--   external solver or numerical oracle is involved.

import Definitions.hex_84.hex_74.Def_MetricVoting_LP_Certificates

/-!
# Exact optimization of finite rational linear programs

Fourier--Motzkin elimination already decides feasibility.  This module adds
one objective coordinate, eliminates all primal coordinates, and reads the
resulting one-dimensional projection.  The resulting procedure distinguishes
infeasibility, unboundedness, and an attained rational optimum.  Its
correctness is proved from the exact one-step elimination theorem, so no
external solver or numerical oracle is involved.
-/

set_option autoImplicit false

namespace MetricVoting.LP.Optimization

open scoped BigOperators
open FourierMotzkin Certificates

universe w

/-- A finite rational inequality system whose variable space is `Fin n`. -/
structure FiniteSystem (n : ℕ) where
  Index : Type w
  indexFintype : Fintype Index
  indexDecidableEq : DecidableEq Index
  row : Index → Constraint n

namespace FiniteSystem

instance {n : ℕ} (s : FiniteSystem n) : Fintype s.Index := s.indexFintype

instance {n : ℕ} (s : FiniteSystem n) : DecidableEq s.Index :=
  s.indexDecidableEq

/-- Semantic feasibility of a packaged finite system. -/
def Feasible {n : ℕ} (s : FiniteSystem n) : Prop :=
  FourierMotzkin.Feasible s.row

/-- One packaged Fourier--Motzkin elimination round. -/
def eliminate {n : ℕ} (s : FiniteSystem (n + 1)) : FiniteSystem n where
  Index := ElimIndex s.row
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  row := FourierMotzkin.eliminate s.row

theorem feasible_eliminate_iff {n : ℕ} (s : FiniteSystem (n + 1)) :
    s.eliminate.Feasible ↔ s.Feasible :=
  FourierMotzkin.feasible_eliminate_iff s.row

/-- Eliminate the first `n` coordinates and retain the last coordinate. -/
def projectToOne : (n : ℕ) → FiniteSystem (n + 1) → FiniteSystem 1
  | 0, s => s
  | n + 1, s => projectToOne n s.eliminate

theorem feasible_projectToOne_iff :
    ∀ (n : ℕ) (s : FiniteSystem (n + 1)),
      (projectToOne n s).Feasible ↔ s.Feasible
  | 0, _ => Iff.rfl
  | n + 1, s =>
      (feasible_projectToOne_iff n s.eliminate).trans
        (feasible_eliminate_iff s)

/-- Executable feasibility test for a packaged rational system. -/
def decideFeasible {n : ℕ} (s : FiniteSystem n) : Bool :=
  FourierMotzkin.decideFeasible n s.row

theorem decideFeasible_eq_true_iff {n : ℕ} (s : FiniteSystem n) :
    s.decideFeasible = true ↔ s.Feasible :=
  FourierMotzkin.decideFeasible_eq_true_iff n s.row

end FiniteSystem

/-- Append an objective value as the last coordinate. -/
def appendObjective {n : ℕ} (x : Fin n → ℚ) (t : ℚ) : Fin (n + 1) → ℚ :=
  Fin.snoc x t

@[simp]
theorem appendObjective_castSucc {n : ℕ} (x : Fin n → ℚ) (t : ℚ)
    (i : Fin n) :
    appendObjective x t i.castSucc = x i := by
  simp [appendObjective]

@[simp]
theorem appendObjective_last {n : ℕ} (x : Fin n → ℚ) (t : ℚ) :
    appendObjective x t (Fin.last n) = t := by
  simp [appendObjective]

/-- Extend an original row by a zero objective coefficient. -/
def extendRow {n : ℕ} (c : Constraint n) : Constraint (n + 1) where
  coeff := Fin.lastCases 0 c.coeff
  rhs := c.rhs

/-- The inequality `t - objective(x) ≤ 0`. -/
def objectiveUpperRow {n : ℕ} (objective : Fin n → ℚ) : Constraint (n + 1) where
  coeff := Fin.lastCases 1 (fun i ↦ -objective i)
  rhs := 0

/-- The inequality `objective(x) - t ≤ 0`. -/
def objectiveLowerRow {n : ℕ} (objective : Fin n → ℚ) : Constraint (n + 1) where
  coeff := Fin.lastCases (-1) objective
  rhs := 0

theorem extendRow_eval_appendObjective {n : ℕ} (c : Constraint n)
    (x : Fin n → ℚ) (t : ℚ) :
    (extendRow c).eval (appendObjective x t) = c.eval x := by
  rw [Constraint.eval, Fin.sum_univ_castSucc]
  simp [extendRow, appendObjective, Constraint.eval]

theorem objectiveUpperRow_eval_appendObjective {n : ℕ}
    (objective x : Fin n → ℚ) (t : ℚ) :
    (objectiveUpperRow objective).eval (appendObjective x t) =
      t - objectiveValue objective x := by
  rw [Constraint.eval, Fin.sum_univ_castSucc]
  simp [objectiveUpperRow, appendObjective, objectiveValue]
  ring

theorem objectiveLowerRow_eval_appendObjective {n : ℕ}
    (objective x : Fin n → ℚ) (t : ℚ) :
    (objectiveLowerRow objective).eval (appendObjective x t) =
      objectiveValue objective x - t := by
  rw [Constraint.eval, Fin.sum_univ_castSucc]
  simp [objectiveLowerRow, appendObjective, objectiveValue]
  ring

/-- The graph of the objective over the original feasible set, written as a
finite inequality system. -/
def objectiveGraph {n : ℕ} (s : FiniteSystem n) (objective : Fin n → ℚ) :
    FiniteSystem (n + 1) where
  Index := s.Index ⊕ Bool
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  row
    | Sum.inl i => extendRow (s.row i)
    | Sum.inr false => objectiveUpperRow objective
    | Sum.inr true => objectiveLowerRow objective

theorem objectiveGraph_holds_iff {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) (x : Fin n → ℚ) (t : ℚ) :
    (∀ i, ((objectiveGraph s objective).row i).Holds
        (appendObjective x t)) ↔
      (∀ i, (s.row i).Holds x) ∧ objectiveValue objective x = t := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := h (Sum.inl i)
      change (extendRow (s.row i)).Holds (appendObjective x t) at hi
      simpa [Constraint.Holds, extendRow_eval_appendObjective] using hi
    · have hu := h (Sum.inr false)
      have hl := h (Sum.inr true)
      change (objectiveUpperRow objective).Holds (appendObjective x t) at hu
      change (objectiveLowerRow objective).Holds (appendObjective x t) at hl
      have hu' : t - objectiveValue objective x ≤ 0 := by
        rw [Constraint.Holds, objectiveUpperRow_eval_appendObjective] at hu
        simpa [objectiveUpperRow] using hu
      have hl' : objectiveValue objective x - t ≤ 0 := by
        rw [Constraint.Holds, objectiveLowerRow_eval_appendObjective] at hl
        simpa [objectiveLowerRow] using hl
      linarith
  · rintro ⟨hs, hobj⟩ i
    rcases i with i | b
    · change (extendRow (s.row i)).Holds (appendObjective x t)
      simpa [Constraint.Holds, extendRow_eval_appendObjective] using hs i
    · cases b
      · change (objectiveUpperRow objective).Holds (appendObjective x t)
        rw [Constraint.Holds, objectiveUpperRow_eval_appendObjective]
        simpa [objectiveUpperRow, hobj]
      · change (objectiveLowerRow objective).Holds (appendObjective x t)
        rw [Constraint.Holds, objectiveLowerRow_eval_appendObjective]
        simpa [objectiveLowerRow, hobj]

theorem objectiveGraph_feasible_iff {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) :
    (objectiveGraph s objective).Feasible ↔ s.Feasible := by
  constructor
  · rintro ⟨z, hz⟩
    let x : Fin n → ℚ := fun i ↦ z i.castSucc
    let t : ℚ := z (Fin.last n)
    have hzform : z = appendObjective x t := by
      funext i
      exact Fin.lastCases (by simp [appendObjective, t])
        (fun j ↦ by simp [appendObjective, x]) i
    refine ⟨x, ?_⟩
    exact (objectiveGraph_holds_iff s objective x t).1
      (by simpa only [← hzform] using hz) |>.1
  · rintro ⟨x, hx⟩
    refine ⟨appendObjective x (objectiveValue objective x), ?_⟩
    exact (objectiveGraph_holds_iff s objective x
      (objectiveValue objective x)).2 ⟨hx, rfl⟩

/-- The exact set of attainable objective values after eliminating every
primal coordinate. -/
def objectiveProjection {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) : FiniteSystem 1 :=
  (objectiveGraph s objective).projectToOne n

theorem objectiveProjection_feasible_iff {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) :
    (objectiveProjection s objective).Feasible ↔ s.Feasible := by
  exact (FiniteSystem.feasible_projectToOne_iff n
    (objectiveGraph s objective)).trans
      (objectiveGraph_feasible_iff s objective)

/-- Repeated elimination preserves not only feasibility but the exact value
of the final coordinate. -/
theorem holds_projectToOne_iff :
    ∀ (n : ℕ) (s : FiniteSystem (n + 1)) (t : ℚ),
      (∀ i, ((FiniteSystem.projectToOne n s).row i).Holds (fun _ ↦ t)) ↔
        ∃ x : Fin n → ℚ,
          ∀ i, (s.row i).Holds (appendObjective x t)
  | 0, s, t => by
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        simpa [FiniteSystem.projectToOne, appendObjective] using h
      · rintro ⟨x, hx⟩
        simpa [FiniteSystem.projectToOne, appendObjective,
          Subsingleton.elim x Fin.elim0] using hx
  | n + 1, s, t => by
      constructor
      · intro h
        have h' := (holds_projectToOne_iff n s.eliminate t).1 h
        rcases h' with ⟨y, hy⟩
        obtain ⟨z, hz⟩ := FourierMotzkin.eliminate_complete s.row
          (appendObjective y t) hy
        let x : Fin (n + 1) → ℚ := Fin.cons z y
        refine ⟨x, ?_⟩
        have hform : Fin.cons z (appendObjective y t) = appendObjective x t := by
          exact Fin.cons_snoc_eq_snoc_cons z y t
        simpa only [← hform] using hz
      · rintro ⟨x, hx⟩
        let y : Fin n → ℚ := fun i ↦ x i.succ
        have htail : (fun i ↦ appendObjective x t i.succ) =
            appendObjective y t := by
          funext i
          exact Fin.lastCases (by simp [appendObjective, y])
            (fun j ↦ by
              have heq : j.castSucc.succ = j.succ.castSucc := rfl
              calc
                appendObjective x t j.castSucc.succ =
                    appendObjective x t j.succ.castSucc := congrArg _ heq
                _ = x j.succ := by
                  simpa only [appendObjective] using
                    (@Fin.snoc_castSucc (n + 1) (fun _ ↦ ℚ) t x j.succ)
                _ = appendObjective y t j.castSucc := by
                  simp [appendObjective, y]) i
        apply (holds_projectToOne_iff n s.eliminate t).2
        refine ⟨y, ?_⟩
        intro q
        apply FourierMotzkin.eliminate_sound s.row
          (appendObjective x t 0) (appendObjective y t)
        intro i
        have hform : Fin.cons (appendObjective x t 0)
            (appendObjective y t) = appendObjective x t := by
          rw [← htail]
          exact Fin.cons_self_tail (appendObjective x t)
        rw [hform]
        exact hx i

theorem objectiveProjection_holds_iff {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) (t : ℚ) :
    (∀ i, ((objectiveProjection s objective).row i).Holds (fun _ ↦ t)) ↔
      ∃ x : Fin n → ℚ,
        (∀ i, (s.row i).Holds x) ∧ objectiveValue objective x = t := by
  constructor
  · intro ht
    obtain ⟨x, hx⟩ :=
      (holds_projectToOne_iff n (objectiveGraph s objective) t).1 ht
    exact ⟨x, (objectiveGraph_holds_iff s objective x t).1 hx⟩
  · rintro ⟨x, hx, hobj⟩
    apply (holds_projectToOne_iff n (objectiveGraph s objective) t).2
    exact ⟨x, (objectiveGraph_holds_iff s objective x t).2 ⟨hx, hobj⟩⟩

/-- Exact outcomes returned by rational LP optimization. -/
inductive Result where
  | infeasible
  | unbounded
  | optimal (value : ℚ)
deriving DecidableEq, Repr

namespace FiniteSystem

/-- Indices of genuine upper bounds in a one-dimensional projection. -/
def upperIndices (s : FiniteSystem 1) : Finset s.Index :=
  Finset.univ.filter fun i ↦ 0 < (s.row i).coeff 0

/-- The rational upper bound supplied by one positive-coefficient row. -/
def upperValue (s : FiniteSystem 1) (i : s.Index) : ℚ :=
  (s.row i).rhs / (s.row i).coeff 0

/-- All upper bounds in the one-dimensional projection. -/
def upperValues (s : FiniteSystem 1) : Finset ℚ :=
  (s.upperIndices.image fun i ↦ s.upperValue i)

end FiniteSystem

/-- Read infeasibility, unboundedness, or the least projected upper bound
from a one-dimensional Fourier--Motzkin projection. -/
def solveProjection (p : FiniteSystem 1) : Result :=
  if p.decideFeasible = false then
    .infeasible
  else if h : p.upperValues.Nonempty then
    .optimal (p.upperValues.min' h)
  else
    .unbounded

/-- Exact finite rational LP solver. -/
def solve {n : ℕ} (s : FiniteSystem n) (objective : Fin n → ℚ) : Result :=
  solveProjection (objectiveProjection s objective)

theorem oneDimensional_holds_iff (s : FiniteSystem 1) (t : ℚ) :
    (∀ i, (s.row i).Holds (fun _ ↦ t)) ↔
      ∀ i, (s.row i).coeff 0 * t ≤ (s.row i).rhs := by
  simp [Constraint.Holds, Constraint.eval, mul_comm]

theorem le_upperValue_of_holds (s : FiniteSystem 1) {t : ℚ}
    (ht : ∀ i, (s.row i).Holds (fun _ ↦ t))
    {i : s.Index} (hi : i ∈ s.upperIndices) :
    t ≤ s.upperValue i := by
  have hpos : 0 < (s.row i).coeff 0 := (Finset.mem_filter.1 hi).2
  apply (le_div_iff₀ hpos).2
  have hrow := (oneDimensional_holds_iff s t).1 ht i
  simpa [mul_comm] using hrow

theorem minUpperValue_is_feasible (s : FiniteSystem 1)
    (hfeas : s.Feasible) (hu : s.upperValues.Nonempty) :
    ∀ i, (s.row i).Holds (fun _ ↦ s.upperValues.min' hu) := by
  rcases hfeas with ⟨x, hx⟩
  let t₀ := x 0
  have hx' : ∀ i, (s.row i).coeff 0 * t₀ ≤ (s.row i).rhs :=
    (oneDimensional_holds_iff s t₀).1 (by simpa [t₀] using hx)
  rw [oneDimensional_holds_iff]
  intro i
  rcases lt_trichotomy ((s.row i).coeff 0) 0 with hneg | hzero | hpos
  · have ht₀_le_min : t₀ ≤ s.upperValues.min' hu := by
      apply Finset.le_min'
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨j, hj, rfl⟩
      exact le_upperValue_of_holds s (by simpa [t₀] using hx) hj
    have hmul := mul_le_mul_of_nonpos_left ht₀_le_min (le_of_lt hneg)
    exact hmul.trans (hx' i)
  · simpa [hzero] using hx' i
  · have hmem : s.upperValue i ∈ s.upperValues := by
      apply Finset.mem_image.2
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩, rfl⟩
    have hmin := Finset.min'_le s.upperValues (s.upperValue i) hmem
    simpa [mul_comm] using (le_div_iff₀ hpos).1 hmin

theorem no_upper_unbounded (s : FiniteSystem 1)
    (hfeas : s.Feasible) (hu : ¬ s.upperValues.Nonempty) :
    ∀ M : ℚ, ∃ t : ℚ,
      (∀ i, (s.row i).Holds (fun _ ↦ t)) ∧ M ≤ t := by
  rcases hfeas with ⟨x, hx⟩
  intro M
  let t₀ := x 0
  let t := max M t₀
  refine ⟨t, ?_, le_max_left _ _⟩
  rw [oneDimensional_holds_iff]
  intro i
  have hnonpos : (s.row i).coeff 0 ≤ 0 := by
    by_contra h
    have hpos : 0 < (s.row i).coeff 0 := lt_of_not_ge h
    apply hu
    refine ⟨s.upperValue i, ?_⟩
    apply Finset.mem_image.2
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩, rfl⟩
  have ht₀ : t₀ ≤ t := le_max_right _ _
  have hmul := mul_le_mul_of_nonpos_left ht₀ hnonpos
  have hxi := (oneDimensional_holds_iff s t₀).1
    (by simpa [t₀] using hx) i
  exact hmul.trans hxi

/-- Kernel-checked meaning of every result returned by `solve`. -/
theorem solve_spec {n : ℕ} (s : FiniteSystem n) (objective : Fin n → ℚ) :
    match solve s objective with
    | .infeasible => ¬ s.Feasible
    | .unbounded => UnboundedAbove s.row objective
    | .optimal q =>
        (∃ x : Fin n → ℚ,
          (∀ i, (s.row i).Holds x) ∧ objectiveValue objective x = q) ∧
        ∀ x : Fin n → ℚ,
          (∀ i, (s.row i).Holds x) → objectiveValue objective x ≤ q := by
  let p := objectiveProjection s objective
  change match solveProjection p with
    | .infeasible => ¬ s.Feasible
    | .unbounded => UnboundedAbove s.row objective
    | .optimal q =>
        (∃ x : Fin n → ℚ,
          (∀ i, (s.row i).Holds x) ∧ objectiveValue objective x = q) ∧
        ∀ x : Fin n → ℚ,
          (∀ i, (s.row i).Holds x) → objectiveValue objective x ≤ q
  by_cases hf : p.decideFeasible = false
  · simp only [solveProjection, hf, if_pos]
    intro hs
    have hp : p.Feasible := (objectiveProjection_feasible_iff s objective).2 hs
    have := (FiniteSystem.decideFeasible_eq_true_iff p).2 hp
    simp [hf] at this
  · have hftrue : p.decideFeasible = true := by
      cases h : p.decideFeasible <;> simp_all
    have hp : p.Feasible := (FiniteSystem.decideFeasible_eq_true_iff p).1 hftrue
    by_cases hu : p.upperValues.Nonempty
    · simp only [solveProjection, hf, if_false, hu, dif_pos]
      let q := p.upperValues.min' hu
      have hqfeas := minUpperValue_is_feasible p hp hu
      have hq := (objectiveProjection_holds_iff s objective q).1 hqfeas
      refine ⟨hq, ?_⟩
      intro x hx
      have hproj : ∀ i, (p.row i).Holds
          (fun _ ↦ objectiveValue objective x) :=
        (objectiveProjection_holds_iff s objective
          (objectiveValue objective x)).2 ⟨x, hx, rfl⟩
      apply Finset.le_min'
      intro bound hbound
      rcases Finset.mem_image.1 hbound with ⟨i, hi, rfl⟩
      exact le_upperValue_of_holds p hproj hi
    · simp only [solveProjection, hf, if_false, hu, dif_neg]
      intro M
      obtain ⟨t, ht, hMt⟩ := no_upper_unbounded p hp hu M
      obtain ⟨x, hx, hobj⟩ :=
        (objectiveProjection_holds_iff s objective t).1 ht
      exact ⟨x, hx, by simpa [hobj] using hMt⟩

/-- A computed optimum is a strong duality statement in value form: it is
both attained by a feasible primal point and is an upper bound on every
feasible point. -/
theorem solve_optimal_iff {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) (q : ℚ) :
    solve s objective = .optimal q →
      (∃ x : Fin n → ℚ,
        (∀ i, (s.row i).Holds x) ∧ objectiveValue objective x = q) ∧
      ∀ x : Fin n → ℚ,
        (∀ i, (s.row i).Holds x) → objectiveValue objective x ≤ q := by
  intro h
  have hs := solve_spec s objective
  rw [h] at hs
  exact hs

end MetricVoting.LP.Optimization


