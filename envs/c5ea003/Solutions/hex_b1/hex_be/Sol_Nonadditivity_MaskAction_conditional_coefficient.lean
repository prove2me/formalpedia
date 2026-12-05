-- Prove2me | solution 1 for Nonadditivity.MaskAction.conditional_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:36.350736+00:00
-- url     : https://prove2.me/submissions/54b37239-3bdf-4bc3-aca2-b971156b8e73

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_38.hex_07.Thm_Nonadditivity_MaskAction_maskedCharacter

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/

open Nonadditivity
open Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]





open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (b : Fin m → Bool) (X : Matrix d d ℂ) (v : Fin m → ZMod p) :
    ((conditionalChannel b U).map X * W v).trace =
      if ∀ i, v i ≠ 0 → b i = true then (X * W v).trace else 0 := by
  let D : ℂ := Fintype.card (Fin m → ZMod p)
  have each (y : Fin m → ZMod p) :
      ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v).trace =
      ZMod.stdAddChar (∑ i, y i * v i) * (X * W v).trace := by
    calc
      _ = (X * ((U y : Matrix d d ℂ)ᴴ * W v) * (U y : Matrix d d ℂ)).trace := by
        rw [show (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v =
          (U y : Matrix d d ℂ) * (X * ((U y : Matrix d d ℂ)ᴴ * W v)) by simp [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.mul_assoc, hconj]; simp
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, each,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  change (∑ y, (1 / D) * (ZMod.stdAddChar (∑ i, erase b y i * v i) * (X * W v).trace)) = _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum, one_div, ← div_eq_inv_mul, maskedCharacter]
  split_ifs <;> simp
