-- Prove2me | solution 1 for Nonadditivity.AxisSpectrum.shift
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:29.752597+00:00
-- url     : https://prove2.me/submissions/70845356-4ffc-4e70-a657-d9be4621fabe

import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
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

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/

open Nonadditivity
open Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)
include ha

theorem solution [Fintype V] [Nonempty R] (h₂ : (2:ZMod p)≠0) (w : V) (x : ZMod p) :
    X.W w*projection B X v x = projection B X v (x+B v w)*X.W w := by
  have hm : X.W w*projection B X v x*(X.W w)ᴴ = projection B X v (x+B v w) := by
    unfold projection
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      ChartFourier.conjugate B X ha h₂,smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [coeff,coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    simp [(ha.neg_eq v w).symm]
    ring
  have hu := (Unitary.mem_iff.mp (WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero w)).1
  have h := congrArg (fun z => z*X.W w) hm
  simpa only [Matrix.mul_assoc,show (X.W w)ᴴ*X.W w=1 from hu,Matrix.mul_one] using h
