-- Prove2me | solution 1 for Nonadditivity.MaskedPurity.parseval
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:32.097476+00:00
-- url     : https://prove2.me/submissions/900d39a5-99c7-425d-8bbf-1d44f233fc42

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional entropy of physical states from their surviving Weyl coefficients. -/

open Nonadditivity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

theorem solution (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) :
    (Fintype.card d : ℝ) * ρ.purity = ∑ i, Complex.normSq (ρ.matrix * W i).trace := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul,
      horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun i => (W i)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have h := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c := fun i => B.repr ρ.matrix i
  have hsum : ∑ i, c i • (W i)ᴴ = ρ.matrix := by simpa [hB, c] using B.sum_repr ρ.matrix
  have hc (i : V) : D * c i = (ρ.matrix * W i).trace := by rw [← coordinate, hsum]
  have adj (i : V) : (ρ.matrix * (W i)ᴴ).trace = conj (ρ.matrix * W i).trace := by
    change _ = star _
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq]
  have hs : (ρ.matrix * ρ.matrix).trace = ∑ i, c i * (ρ.matrix * (W i)ᴴ).trace := by
    conv_lhs => arg 1; rhs; rw [← hsum]
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have heq : D * (ρ.purity : ℂ) = ∑ i, (Complex.normSq (ρ.matrix * W i).trace : ℂ) := by
    rw [← ρ.trace_square_eq_purity, hs, Finset.mul_sum]
    simp [← mul_assoc, hc, adj, Complex.mul_conj]
  dsimp [D] at heq
  exact_mod_cast heq
