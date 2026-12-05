-- Prove2me | solution 1 for Nonadditivity.ShiftTests.shift_readout
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:06.036961+00:00
-- url     : https://prove2.me/submissions/b32a7c4d-4513-4ab6-b83c-4ff1fb9568a3

import Definitions.hex_93.hex_07.Def_CapacityGap_ShiftTests
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged

/-! The Fourier readout in Proposition 9. -/

noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
namespace Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]



/-- Its matrix element on a vectorized Fourier coefficient. -/
theorem record_acceptance (C : Matrix M M ℂ) (E : X → Matrix M M ℂ)
    (hE : ∀ x, (E x).IsHermitian) (s : X) :
    (∑ i, star (Flagged.bellAmplitude C i) *
      (shiftTest E s *ᵥ Flagged.bellAmplitude C) i) =
      ∑ x, (Cᴴ * (E (x+s) * C * E x)).trace := by
  classical
  simp only [shiftTest, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Flagged.bell_displacement, (hE x).eq, Flagged.bell_overlap]

omit [Fintype V] in
/-- Trace orthogonality kills distinct word labels after inserting a spectral
projection from a fresh coordinate. No commutativity of the word algebra is needed. -/
theorem no_cross_terms [Fintype J] [AddCommGroup G] [DecidableEq G]
    (W : G → Matrix R R ℂ) (φ : G → G → ℂ)
    (hmul : ∀ a b, W a * W b = φ a b • W (a+b))
    (hadj : ∀ a, (W a)ᴴ = W (-a)) (htr : ∀ a, a ≠ 0 → (W a).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (coeff : J → ℂ) (v w : V) (hv : v ≠ w) :
    ((W (label v))ᴴ * W (label w) * (∑ j, coeff j • W (axis j))).trace = 0 := by
  simp only [hadj, hmul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  have hz (j : J) : (W (-label v + label w + axis j)).trace = 0 :=
    htr _ (fun h => hv (separate _ _ j h))
  simp [hz]

omit [Fintype V] [Fintype X] in
/-- The residual Fourier contribution of two word labels and two eigenvalue windows. -/
private theorem residual_term [DecidableEq V] [DecidableEq X] [DecidableEq R]
    (W : V → unitary (Matrix R R ℂ)) (D : X → Matrix R R ℂ) (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W w : Matrix R R ℂ) * D x = D (x+s w) * W w)
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (hcross : ∀ v w x, v ≠ w → (((W v : Matrix R R ℂ)ᴴ * W w) * D x).trace = 0)
    (v w : V) (x y : X) :
    (((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y).trace =
      if v=w then if x=y+s w then r else 0 else 0 := by
  have h1 : ((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y =
      (W v : Matrix R R ℂ)ᴴ * (D x * D (y+s w)) * W w := by
    simp only [Matrix.mul_assoc]
    rw [hmove w y]
  rw [h1, hproj]
  by_cases hx : x=y+s w
  · rw [if_pos hx, Matrix.mul_assoc, ← hmove, ← Matrix.mul_assoc]
    by_cases h : v=w
    · subst w
      simp [hr, hx, ← Matrix.star_eq_conjTranspose]
    · simp [h, hcross _ _ _ h]
  · simp [hx]



section Packing
open scoped MatrixOrder













end Packing

end Nonadditivity.ShiftTests

end

/-! The Fourier readout in Proposition 9. -/


open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
open Nonadditivity
open Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]

theorem solution [Fintype J] [AddCommGroup G] [DecidableEq G]
    [DecidableEq R] [DecidableEq X]
    (W : G → unitary (Matrix R R ℂ)) (φ : G → G → ℂ)
    (hmul : ∀ a b, (W a : Matrix R R ℂ) * W b = φ a b • (W (a+b) : Matrix R R ℂ))
    (hadj : ∀ a, ((W a : Matrix R R ℂ))ᴴ = W (-a))
    (htr : ∀ a, a ≠ 0 → (W a : Matrix R R ℂ).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (D : X → Matrix R R ℂ) (c : X → J → ℂ)
    (hD : ∀ x, D x = ∑ j, c x j • (W (axis j) : Matrix R R ℂ))
    (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W (label w) : Matrix R R ℂ) * D x = D (x+s w) * W (label w))
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (C : V → Matrix M M ℂ) (E : X → Matrix M M ℂ) (hE : ∀ x, (E x).IsHermitian) :
    let B := ∑ w, C w ⊗ₖ (W (label w) : Matrix R R ℂ)
    let P := ∑ x, E x ⊗ₖ D x
    (Bᴴ * P * B * P).trace = r * ∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
      (shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i := by
  classical
  dsimp only
  have hcross (v w : V) (x : X) (hv : v ≠ w) :
      (((W (label v) : Matrix R R ℂ)ᴴ * W (label w)) * D x).trace = 0 := by
    rw [hD]
    exact no_cross_terms (fun a => (W a : Matrix R R ℂ)) φ hmul hadj htr label axis
      separate (c x) v w hv
  have traceTerm := residual_term (fun w => W (label w)) D s r hmove hproj hr hcross
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    traceTerm, record_acceptance _ E hE]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, mul_comm r, Matrix.mul_assoc]
