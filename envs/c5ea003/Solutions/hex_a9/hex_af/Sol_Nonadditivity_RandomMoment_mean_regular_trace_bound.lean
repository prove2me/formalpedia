-- Prove2me | solution 1 for Nonadditivity.RandomMoment.mean_regular_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:23.35831+00:00
-- url     : https://prove2.me/submissions/97e3bbcb-ca9b-409a-9574-4b173808c5cb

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
import Theorems.hex_2c.hex_84.Thm_Nonadditivity_RandomForm_average_linear_character
import Theorems.hex_20.hex_1a.Thm_Nonadditivity_RandomForm_surviving_array_weight
import Theorems.hex_f8.hex_9a.Thm_Nonadditivity_RandomMoment_shift_mul

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/

noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]







private theorem collect_phase {K : Type*} [CommRing K] (J : UpperPairs ι → K) (W : τ → ι → K) :
    (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) = ∑ e, J e * rowPairing W e := by
  let f (s t : τ) (e : UpperPairs ι) := J e * (if s < t then
    W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0)
  calc
    _ = ∑ s, ∑ t, ∑ e, f s t e := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s < t <;> simp [f, h, alternating, mul_comm (W t _)]
    _ = ∑ s, ∑ e, ∑ t, f s t e := Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ e, ∑ s, ∑ t, f s t e := Finset.sum_comm
    _ = _ := by simp only [rowPairing, Finset.mul_sum, f]





/-- Averaging the actual time-ordered alternating phase over all random forms
leaves precisely the words with pairwise isotropic rows. -/
theorem average_alternating_word_phase {p : ℕ} [NeZero p] (W : τ → ι → ZMod p) :
    (∑ J : UpperPairs ι → ZMod p,
      ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0)) /
      (Fintype.card (UpperPairs ι → ZMod p) : ℂ) =
      if ∀ e, rowPairing W e = 0 then 1 else 0 := by
  simp_rw [collect_phase]
  exact average_linear_character _ _









end Nonadditivity.RandomForm

end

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



private theorem mean_trace {n : ℕ} (z : ℝ) :
    ((∑ J : Nonadditivity.RandomMoment.Form p m, (radialOperator J z ^ n).trace / (Fintype.card (Nonadditivity.RandomMoment.V p m) : ℂ)) /
      (Fintype.card (Nonadditivity.RandomMoment.Form p m) : ℂ)).re =
      ∑ W : Fin n → Nonadditivity.RandomMoment.V p m, if (∑ s, W s = 0) ∧ (∀ e, rowPairing W e = 0)
        then Nonadditivity.RandomMoment.wordWeight z W else 0 := by
  classical
  simp_rw [normalized_trace_expansion]
  rw [Finset.sum_comm, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ s, W s = 0
  · simp only [h, if_true, true_and]
    rw [← Finset.mul_sum, mul_div_assoc, average_alternating_word_phase]
    split_ifs <;> simp [Nonadditivity.RandomMoment.wordWeight, Nonadditivity.RandomMoment.wt, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  · simp [h]

omit [NeZero p] in
private theorem weight_transpose {n : ℕ} (z : ℝ) (W : Fin n → Nonadditivity.RandomMoment.V p m) :
    Nonadditivity.RandomMoment.wordWeight z W = ∏ i, z ^ Nonadditivity.RandomMoment.wt (fun s => W s i) := by
  classical
  have he {I : Type} [Fintype I] (v : I → ZMod p) :
      z ^ Nonadditivity.RandomMoment.wt v = ∏ i, if v i = 0 then 1 else z := by
    rw [Nonadditivity.RandomMoment.wt, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp
  simp_rw [Nonadditivity.RandomMoment.wordWeight, he]
  exact Finset.prod_comm



omit [NeZero p] in
private theorem row_conditions {n : ℕ} (W : Fin n → Nonadditivity.RandomMoment.V p m) :
    (∀ e, rowPairing W e = 0) ↔ ∀ i j, Nonadditivity.RandomMoment.pairing (fun s => W s i) (fun s => W s j) = 0 := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h ⟨(i,j), hij⟩
    · simp [Nonadditivity.RandomMoment.pairing, mul_comm]
    · have hji := h ⟨(j,i), hij⟩
      change Nonadditivity.RandomMoment.pairing (fun s => W s j) (fun s => W s i) = 0 at hji
      have hneg : Nonadditivity.RandomMoment.pairing (fun s => W s i) (fun s => W s j) =
          -Nonadditivity.RandomMoment.pairing (fun s => W s j) (fun s => W s i) := by
        simp only [Nonadditivity.RandomMoment.pairing, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
      rw [hneg, hji, neg_zero]
  · intro h e
    exact h e.val.1 e.val.2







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

theorem solution {p : ℕ} [Fact p.Prime] (m b : ℕ) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤
      (p : ℝ) ^ ((2*b)*(2*b)) * (1 + ((p : ℝ) - 1) * z^2) ^ (b*m) := by
  rw [mean_trace]
  rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Fin (2*b)) => ZMod p)).sum_comp]
  have same (X : Fin m → Fin (2*b) → ZMod p) :
      (if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧
        (∀ e, rowPairing (fun s i => X i s) e = 0) then Nonadditivity.RandomMoment.wordWeight z (fun s i => X i s) else 0) =
      (if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, Nonadditivity.RandomMoment.pairing (X i) (X j) = 0) then
        ∏ i, z ^ Nonadditivity.RandomMoment.wt (X i) else 0) := by
    have closed : (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ↔ ∀ i, ∑ s, X i s = 0 := by
      simp [funext_iff, Finset.sum_apply]
    simp only [closed, row_conditions, weight_transpose]
  change (∑ X : Fin m → Fin (2*b) → ZMod p,
    if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧ (∀ e, rowPairing (fun s i => X i s) e = 0)
    then Nonadditivity.RandomMoment.wordWeight z (fun s i => X i s) else 0) ≤ _
  simp_rw [same]
  simpa only [ZMod.card, Nonadditivity.RandomMoment.wt, Nonadditivity.RandomMoment.pairing] using RandomForm.surviving_array_weight (K := ZMod p) m b z hz0 hz1
