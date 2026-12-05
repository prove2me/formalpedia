-- Prove2me | solution 1 for Nonadditivity.ChartFourier.characters
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:10:31.464824+00:00
-- url     : https://prove2.me/submissions/709a1b86-4757-47d1-8d9e-0016f51181e0

import Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/

open Nonadditivity
open Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

theorem solution (hn : B.Nondegenerate) (w t : V) :
    ∑ v, ZMod.stdAddChar (B v w) * star (ZMod.stdAddChar (B v t)) =
      if w=t then (Fintype.card V:ℂ) else 0 := by
  let ψ := ZMod.stdAddChar.compAddMonoidHom (B.flip (w-t)).toAddMonoidHom
  have term (v : V) : ZMod.stdAddChar (B v w)*star (ZMod.stdAddChar (B v t)) = ψ v := by
    have hn' : star (ZMod.stdAddChar (B v t)) = ZMod.stdAddChar (-B v t) := by
      rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
      exact (Circle.coe_inv_eq_conj _).symm
    change _ = ZMod.stdAddChar (B v (w-t))
    rw [hn',←AddChar.map_add_eq_mul,map_sub,sub_eq_add_neg]
  simp_rw [term]
  by_cases h : w=t
  · subst t
    simp [ψ]
  · rw [if_neg h]
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply sub_eq_zero.mp
    apply hn.2
    intro v
    apply ZMod.injective_stdAddChar
    change ψ v = _
    simp [hz]
