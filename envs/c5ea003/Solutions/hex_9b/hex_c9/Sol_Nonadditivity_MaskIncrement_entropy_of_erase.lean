-- Prove2me | solution 1 for Nonadditivity.MaskIncrement.entropy_of_erase
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:18.619598+00:00
-- url     : https://prove2.me/submissions/98c22282-271e-421c-b1a4-59a5ee1e9d96

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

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

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm













theorem same_log (a : DensityMatrix d) :
    (a.matrix * logState a).trace.re = ∑ i, a.weights i * Real.log (a.weights i) := by
  conv_lhs => rw [← spectral_weights a]
  unfold logState spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (basis a : Mat d) * (basis a : Mat d) = 1 from Unitary.coe_star_mul_self _,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul]








































end Nonadditivity.Affinity

end

/-! Umegaki relative entropy of nested erasures is their actual difference
of von Neumann entropies. All logs are evaluated spectrally with log 0 = 0. -/
noncomputable section
namespace Nonadditivity.MaskIncrement
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem log_cfc (b : DensityMatrix d) : logState b = cfc Real.log b.matrix := by
  rw [b.positive.isHermitian.cfc_eq]
  rfl





end Nonadditivity.MaskIncrement

end

/-! Umegaki relative entropy of nested erasures is their actual difference
of von Neumann entropies. All logs are evaluated spectrally with log 0 = 0. -/

open Nonadditivity
open Nonadditivity.MaskIncrement
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {G : Type*} [Fintype G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (a b : DensityMatrix d)
    (hb : (KrausChannel.uniformUnitary U).map a.matrix = b.matrix)
    (hf : ∀ y, Collision.translate U y b.matrix = b.matrix) :
    relativeEntropy a b = b.vonNeumann - a.vonNeumann := by
  have each (y : G) : (Collision.translate U y a.matrix * logState b).trace =
      (a.matrix * logState b).trace := by
    let V : Matrix d d ℂ := U y
    have unit : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
    have cb : Commute b.matrix V := by
      have hh := congrArg (· * V) (hf y)
      change V * b.matrix * Vᴴ * V = b.matrix * V at hh
      simp only [Matrix.mul_assoc, unit, Matrix.mul_one] at hh
      exact hh.symm
    have cm : Commute (logState b) V := (log_cfc b) ▸ cb.cfc_real Real.log
    change (V * a.matrix * Vᴴ * logState b).trace = _
    calc
      _ = (V * (a.matrix * (Vᴴ * logState b))).trace := by simp only [Matrix.mul_assoc]
      _ = (a.matrix * (Vᴴ * (logState b * V))).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [cm.eq, ← Matrix.mul_assoc (Vᴴ), unit, Matrix.one_mul]
  have htrace : (b.matrix * logState b).trace = (a.matrix * logState b).trace := by
    rw [← hb, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    change (∑ y, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
      (Collision.translate U y a.matrix * logState b).trace) = _
    simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    simp [Fintype.card_ne_zero]
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← htrace, same_log, same_log]
  simp only [DensityMatrix.vonNeumann, shannon]
  ring
