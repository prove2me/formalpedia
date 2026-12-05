-- Prove2me | solution 1 for Nonadditivity.MaskAction.maskChannel_block
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:39.127067+00:00
-- url     : https://prove2.me/submissions/93d6bfca-bdec-4b5f-be38-ced80815142f

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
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
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged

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

theorem solution (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (b : Fin m → Bool) (X : Matrix d d ℂ) (i j : d) :
    ((Flagged.maskChannel r hr₀ hr₁ U).map X) (b,i) (b,j) =
      (Tilt.maskMass r b : ℂ) * ((conditionalChannel b U).map X) i j := by
  classical
  let A (y : Fin m → ZMod p) := ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ) i j
  let g (b' : Fin m → Bool) (y : Fin m → ZMod p) : ℂ :=
    if b' = b then ((∏ k, ((if b' k then r else 1-r) / (p:ℝ))) : ℝ) * A (erase b' y) else 0
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Flagged.maskChannel, Flagged.independentChannel, Flagged.channel_entry, if_pos rfl]
  change (∑ x : Fin m → Bool × ZMod p, g (E x).1 (E x).2) = _
  rw [E.sum_comp (fun z => g z.1 z.2), Fintype.sum_prod_type]
  have fixed (a : Fin m → Bool) :
      (∑ y, g a y) = if a = b then
        ∑ y, ((∏ k, ((if a k then r else 1-r)/(p:ℝ))) : ℝ) * A (erase a y) else 0 := by
    by_cases h : a = b <;> simp [g, h]
  simp_rw [fixed]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_div_distrib]
  simp [Tilt.maskMass, A, div_eq_mul_inv, mul_assoc]
