-- Prove2me | solution 1 for Nonadditivity.MaskIntersection.eq_of_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:39.868728+00:00
-- url     : https://prove2.me/submissions/106c8b16-a71d-4633-8164-f15ea9a29af3

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Composition of the physical erasures on a trace-orthogonal Weyl basis. -/

open Nonadditivity
open Channels Entropy
open scoped Matrix

theorem solution {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype V] [Nonempty V] [DecidableEq V] (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (X Y : Matrix d d ℂ) (h : ∀ i, (X * W i).trace = (Y * W i).trace) : X = Y := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun j => (W j)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have hi := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have H (Z : Matrix d d ℂ) (i : V) : (Z * W i).trace = D * B.repr Z i := by
    have e : ∑ j, B.repr Z j • (W j)ᴴ = Z := by simpa [hB] using B.sum_repr Z
    have hh := coordinate (B.repr Z) i
    rwa [e] at hh
  apply B.repr.injective
  ext i
  exact mul_left_cancel₀ hd ((H X i).symm.trans ((h i).trans (H Y i)))
