-- Prove2me | solution 1 for Nonadditivity.RandomMoment.fraction_large_regular_norm_grid
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:39.158035+00:00
-- url     : https://prove2.me/submissions/d5a0aa94-caf6-41be-b5b5-2872a7381079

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
import Theorems.hex_83.hex_d7.Thm_Nonadditivity_RandomMoment_fraction_large_regular_norm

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

theorem solution {p : ℕ} [Fact p.Prime] (d b : ℕ)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1) (R : ℝ) (hR : 0 < R) :
    (((Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Nonadditivity.RandomMoment.Form p (2*d))) ≤
      Z.card * ((p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)) := by
  classical
  let base (z : ℝ) := 1 + ((p : ℝ)-1)*z^2
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hpos (z : ℝ) : 0 < base z := by
    dsimp [base]
    linarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg z)]
  let bad (z : ℝ) := Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p (2*d) => R * (base z)^d ≤ ‖radialOperator J z‖)
  let F := (Fintype.card (Nonadditivity.RandomMoment.Form p (2*d)) : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  let B := (p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)
  have oneBound (z : ℝ) (hz : z ∈ Z) : ((bad z).card : ℝ) / F ≤ B := by
    have h := fraction_large_regular_norm (p := p) (2*d) b z (R*(base z)^d)
      (hZ z hz).1 (hZ z hz).2 (mul_pos hR (pow_pos (hpos z) d))
    apply h.trans_eq
    change (p : ℝ)^(2*d) * ((p : ℝ)^((2*b)*(2*b)) * base z ^ (b * (2*d))) /
      (R * base z ^ d) ^ (2*b) = _
    rw [mul_pow, ← pow_mul, show b*(2*d)=d*(2*b) by ring, div_mul_eq_div_div]
    dsimp [B]
    rw [pow_add]
    field_simp [ne_of_gt (hpos z), ne_of_gt hR]
  have hunion : Finset.univ.filter (fun J : Nonadditivity.RandomMoment.Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖) = Z.biUnion bad := by
    ext J
    simp [bad, base]
  rw [hunion]
  change ((Z.biUnion bad).card : ℝ) / F ≤ (Z.card : ℝ) * B
  apply (div_le_iff₀ hF).mpr
  calc
    _ ≤ ∑ z ∈ Z, ((bad z).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=Z) (t:=bad))
    _ ≤ ∑ _z ∈ Z, B*F := Finset.sum_le_sum (fun z hz => (div_le_iff₀ hF).mp (oneBound z hz))
    _ = _ := by simp [mul_assoc]
