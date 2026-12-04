-- Prove2me | Definitions.hex_7b.hex_f5.Def_MetricVoting_LP_Duality
-- name    : MetricVoting_LP_Duality
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:59:27.581616+00:00
-- url     : https://prove2.me/theorems/7bf5de84-3d15-5948-b0bd-b0aaa9558cbf
-- title:
--   Finite LP dual certificates
-- statement:
--   This module supplies the finite-dimensional weak-duality calculation used to
--   check optimality certificates.  Combined with the exact Fourier--Motzkin
--   separation theorem in `RealOptimization`, it provides both independent
--   certificate checking and a complete exact optimizer for the real semantics of
--   rational programs.

import Definitions.hex_0a.hex_c0.Def_MetricVoting_LP_RealOptimization

/-!
# Finite LP dual certificates

This module supplies the finite-dimensional weak-duality calculation used to
check optimality certificates.  Combined with the exact Fourier--Motzkin
separation theorem in `RealOptimization`, it provides both independent
certificate checking and a complete exact optimizer for the real semantics of
rational programs.
-/

set_option autoImplicit false

namespace MetricVoting.LP.Duality

open scoped BigOperators
open FourierMotzkin Optimization RealOptimization

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Value of a linear objective over a linear ordered field. -/
def objectiveValueAs {n : ℕ} (objective x : Fin n → R) : R :=
  ∑ j, objective j * x j

/-- Classical nonnegative-multiplier dual feasibility for `A x ≤ b`. -/
def DualFeasible {n : ℕ} (s : FiniteSystem n) (objective : Fin n → R)
    (y : s.Index → R) : Prop :=
  (∀ i, 0 ≤ y i) ∧
    ∀ j, ∑ i, y i * (s.row i).coeff j = objective j

/-- Objective of the nonnegative-multiplier dual. -/
def dualValue {n : ℕ} (s : FiniteSystem n) (y : s.Index → R) : R :=
  ∑ i, y i * (s.row i).rhs

/-- Finite LP weak duality, proved by rearranging the finite double sum. -/
theorem weak_duality {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → R) (x : Fin n → R) (y : s.Index → R)
    (hx : ∀ i, HoldsAs (s.row i) x)
    (hy : DualFeasible s objective y) :
    objectiveValueAs objective x ≤ dualValue s y := by
  calc
    objectiveValueAs objective x =
        ∑ j, (∑ i, y i * (s.row i).coeff j) * x j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hy.2 j]
    _ = ∑ j, ∑ i, (y i * (s.row i).coeff j) * x j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, (y i * (s.row i).coeff j) * x j :=
      Finset.sum_comm
    _ = ∑ i, y i * evalAs (s.row i) x := by
      apply Finset.sum_congr rfl
      intro i _
      unfold evalAs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i, y i * (s.row i).rhs := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hx i) (hy.1 i)
    _ = dualValue s y := rfl

/-- A fully checkable primal-dual certificate with equality of values. -/
structure StrongDualityCertificate {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → R) where
  primal : Fin n → R
  dual : s.Index → R
  primal_feasible : ∀ i, HoldsAs (s.row i) primal
  dual_feasible : DualFeasible s objective dual
  equal_values : objectiveValueAs objective primal = dualValue s dual

/-- A primal-dual equality certificate proves global optimality. -/
theorem optimal_of_strongDualityCertificate {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → R) (cert : StrongDualityCertificate s objective) :
    (∀ x : Fin n → R, (∀ i, HoldsAs (s.row i) x) →
      objectiveValueAs objective x ≤ objectiveValueAs objective cert.primal) := by
  intro x hx
  rw [cert.equal_values]
  exact weak_duality s objective x cert.dual hx cert.dual_feasible

/-- The exact solver's `optimal` branch gives the corresponding strong
primal statement for all real feasible points. -/
theorem solve_optimal_real {n : ℕ} (s : FiniteSystem n)
    (objective : Fin n → ℚ) (q : ℚ)
    (hsolve : solve s objective = .optimal q) :
    (∃ x : Fin n → ℝ,
      (∀ i, HoldsAs (s.row i) x) ∧
        realObjectiveValue objective x = (q : ℝ)) ∧
    ∀ x : Fin n → ℝ,
      (∀ i, HoldsAs (s.row i) x) →
        realObjectiveValue objective x ≤ (q : ℝ) := by
  have h := solve_spec_real s objective
  rw [hsolve] at h
  exact h

end MetricVoting.LP.Duality


