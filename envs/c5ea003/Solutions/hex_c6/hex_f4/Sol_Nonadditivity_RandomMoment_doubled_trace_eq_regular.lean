-- Prove2me | solution 1 for Nonadditivity.RandomMoment.doubled_trace_eq_regular
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:15.605863+00:00
-- url     : https://prove2.me/submissions/0f9c8975-a273-4a26-9fa9-2671ca5466ba

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_f8.hex_9a.Thm_Nonadditivity_RandomMoment_shift_mul

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}




private theorem alternating_add_right (J : Nonadditivity.RandomMoment.Form p m) (x y z : Nonadditivity.RandomMoment.V p m) :
    alternating J x (y + z) = alternating J x y + alternating J x z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring



private theorem alternating_sum (J : Nonadditivity.RandomMoment.Form p m) (x : Nonadditivity.RandomMoment.V p m) {I : Type*} (s : Finset I) (f : I → Nonadditivity.RandomMoment.V p m) :
    alternating J x (∑ i ∈ s, f i) = ∑ i ∈ s, alternating J x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alternating]
  | insert i s hi ih => simp [hi, alternating_add_right, ih]

variable [NeZero p]



private theorem shift_zero (J : Nonadditivity.RandomMoment.Form p m) : shift J 0 = 1 := by
  ext a b
  simp [shift, alternating, Matrix.one_apply]



/-- The normalized regular trace is supported at the identity shift. -/
theorem trace_shift (J : Nonadditivity.RandomMoment.Form p m) (v : Nonadditivity.RandomMoment.V p m) :
    (shift J v).trace = if v = 0 then (Fintype.card (Nonadditivity.RandomMoment.V p m) : ℂ) else 0 := by
  by_cases hv : v = 0
  · simp [hv, shift_zero]
  · have hn (i : Nonadditivity.RandomMoment.V p m) : ¬ i = v + i := by
      intro h
      exact hv (add_right_cancel (b := i) (show v + i = 0 + i by simpa using h.symm))
    simp [Matrix.trace, Matrix.diag, shift, hn, hv]





omit [NeZero p] in
private theorem wordPhase_cons {n : ℕ} (J : Nonadditivity.RandomMoment.Form p m) (v : Nonadditivity.RandomMoment.V p m) (W : Fin n → Nonadditivity.RandomMoment.V p m) :
    Nonadditivity.RandomMoment.wordPhase J (Fin.cons v W) = alternating J v (∑ t, W t) + Nonadditivity.RandomMoment.wordPhase J W := by
  unfold Nonadditivity.RandomMoment.wordPhase
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun t : Fin (n+1) => if (0 : Fin (n+1)) < t then _ else _)]
  simp only [lt_self_iff_false, if_false, Fin.succ_pos, if_true, Fin.cons_zero,
    Fin.cons_succ, zero_add, alternating_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp



section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]



omit [DecidableEq d] in
private theorem wordTerm_cons {n : ℕ} (J : Nonadditivity.RandomMoment.Form p m) (U : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ)
    (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w)) (z : ℂ) (v : Nonadditivity.RandomMoment.V p m) (W : Fin n → Nonadditivity.RandomMoment.V p m) :
    Nonadditivity.RandomMoment.wordTerm J U z (Fin.cons v W) = (z ^ Nonadditivity.RandomMoment.wt v • U v) * Nonadditivity.RandomMoment.wordTerm J U z W := by
  simp only [Nonadditivity.RandomMoment.wordTerm, wordPhase_cons, Fin.sum_univ_succ (Fin.cons v W), Fin.cons_zero,
    Fin.cons_succ,
    AddChar.map_add_eq_mul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem power_expansion (J : Nonadditivity.RandomMoment.Form p m) (U : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ)
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (z : ℝ) (n : ℕ) :
    (∑ v, (z : ℂ) ^ Nonadditivity.RandomMoment.wt v • U v) ^ n = ∑ W : Fin n → Nonadditivity.RandomMoment.V p m, Nonadditivity.RandomMoment.wordTerm J U z W := by
  induction n with
  | zero =>
    simp [Nonadditivity.RandomMoment.wordTerm, Nonadditivity.RandomMoment.wordPhase, hzero]
  | succ n ih =>
    rw [pow_succ', ih]
    calc
      _ = ∑ v : Nonadditivity.RandomMoment.V p m, ∑ W : Fin n → Nonadditivity.RandomMoment.V p m, Nonadditivity.RandomMoment.wordTerm J U z (Fin.cons v W) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, wordTerm_cons J U hU, Nonadditivity.RandomMoment.wt]
        exact Finset.sum_comm
      _ = _ := by
        rw [← Fintype.sum_prod_type']
        exact (Fin.consEquiv (fun _ : Fin (n+1) => Nonadditivity.RandomMoment.V p m)).sum_comp (Nonadditivity.RandomMoment.wordTerm J U (z : ℂ))

private theorem trace_formula (J : Nonadditivity.RandomMoment.Form p m) (U : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ) [Nonempty d]
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (htr : ∀ v, (U v).trace = if v = 0 then (Fintype.card d : ℂ) else 0) (z : ℝ) (n : ℕ) :
    ((∑ v, (z : ℂ) ^ Nonadditivity.RandomMoment.wt v • U v) ^ n).trace / (Fintype.card d : ℂ) =
      ∑ W : Fin n → Nonadditivity.RandomMoment.V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ Nonadditivity.RandomMoment.wt (W t)) * ZMod.stdAddChar (Nonadditivity.RandomMoment.wordPhase J W) else 0 := by
  rw [power_expansion J U hzero hU, Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ t, W t = 0 <;>
    simp [Nonadditivity.RandomMoment.wordTerm, Matrix.trace_smul, htr, h, smul_eq_mul]

end Representation

/-- Closed words contribute their ordered phases to the normalized trace;
open words contribute zero. -/
theorem normalized_trace_expansion (J : Nonadditivity.RandomMoment.Form p m) (z : ℝ) (n : ℕ) :
    (radialOperator J z ^ n).trace / (Fintype.card (Nonadditivity.RandomMoment.V p m) : ℂ) =
      ∑ W : Fin n → Nonadditivity.RandomMoment.V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ (Finset.univ.filter (fun i => W t i ≠ 0)).card) *
          ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) else 0 :=
  trace_formula J _ (shift_zero J) (shift_mul J) (trace_shift J) z n

















open scoped Matrix.Norms.L2Operator





section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]









end Physical

end Nonadditivity.RandomMoment

end

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/


open Nonadditivity
open Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation



















open scoped Matrix.Norms.L2Operator






variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution (J : Nonadditivity.RandomMoment.Form p m) (W : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) (n : ℕ) :
    ((∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)) ^ n).trace / (Fintype.card (d × d) : ℂ) =
      (radialOperator J z ^ n).trace / (Fintype.card (Nonadditivity.RandomMoment.V p m) : ℂ) := by
  let U (v : Nonadditivity.RandomMoment.V p m) := (W v) ⊗ₖ (W (-v))
  have hU0 : U 0 = 1 := by simp [U, hzero]
  have hU (v w : Nonadditivity.RandomMoment.V p m) : U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w) := by
    have hJ : alternating J (-v) (-w) = alternating J v w := by simp [alternating]
    simp only [U, ← Matrix.mul_kronecker_mul, hmul, hJ, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, neg_add_rev, add_comm (-w) (-v)]
    rw [← AddChar.map_add_eq_mul, show alternating J v w / 2 + alternating J v w / 2 = alternating J v w by
      field_simp [h2]; ring]
  have htr (v : Nonadditivity.RandomMoment.V p m) : (U v).trace = if v = 0 then (Fintype.card (d × d) : ℂ) else 0 := by
    by_cases h : v=0 <;> simp [U, Matrix.trace_kronecker, htrace, h]
  simp_rw [← hadj]
  rw [normalized_trace_expansion]
  exact trace_formula J U hU0 hU htr z n
