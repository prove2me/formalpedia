-- Prove2me | Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
-- name    : QIT_Information_Renyi_Renyi
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:55.431652+00:00
-- url     : https://prove2.me/theorems/b8cd5b9a-b565-5ce3-b45d-58ae404fc0db
-- title:
--   Quantum Renyi divergences
-- statement:
--   Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
--   tensor-power additivity under `State.prod` (Kronecker product). This is the
--   FQAEP engine layer ,  the Renyi family is the workhorse of the finite-N AEP
--   and one-shot decoupling bounds.
--
--   The definitions expose positive-definite input witnesses and order-domain
--   witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
--   computationally used by `CFC.rpow`, but they keep downstream theorem
--   statements aligned with the mathematical domain.
--
--   Unitary conjugation of a density state. Normalize a positive-definite reference matrix into a density state. Real powers of density matrices are positive semidefinite.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/Renyi.lean

import Definitions.hex_3c.hex_a8.Def_QIT_Information_Entropy_Log2Lemmas
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]













 theorem renyi_cMatrix_rpow_posSemidef (A : CMatrix a) (s : ℝ) :
    (CFC.rpow A s).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))



namespace Classical



end Classical

namespace State

/-- Unitary conjugation of a density state. -/
def unitaryConj (ρ : State a) (U : Matrix.unitaryGroup a ℂ) : State a where
  matrix := (U : CMatrix a) * ρ.matrix * star (U : CMatrix a)
  pos := by
    simpa [Matrix.star_eq_conjTranspose] using
      ρ.pos.mul_mul_conjTranspose_same (U : CMatrix a)
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, ρ.trace_eq_one]

@[simp]
theorem unitaryConj_matrix (ρ : State a) (U : Matrix.unitaryGroup a ℂ) :
    (ρ.unitaryConj U).matrix = (U : CMatrix a) * ρ.matrix * star (U : CMatrix a) :=
  rfl































/-- Normalize a positive-definite reference matrix into a density state. -/
def stateOfPosDefReference [Nonempty a] (σ : CMatrix a) (hσ : σ.PosDef) : State a where
  matrix := (σ.trace.re)⁻¹ • σ
  pos := by
    have htr_pos : 0 < σ.trace.re :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
    exact Matrix.PosSemidef.smul hσ.posSemidef
      (inv_nonneg.mpr (le_of_lt htr_pos))
  trace_eq_one := by
    have htr_pos : 0 < σ.trace.re :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
    have htr_im : σ.trace.im = 0 :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).2.symm
    rw [Matrix.trace_smul]
    apply Complex.ext
    · simp [Complex.real_smul, ne_of_gt htr_pos]
    · simp [Complex.real_smul, htr_im]

@[simp]
theorem stateOfPosDefReference_matrix [Nonempty a] (σ : CMatrix a) (hσ : σ.PosDef) :
    (stateOfPosDefReference σ hσ).matrix = (σ.trace.re)⁻¹ • σ :=
  rfl















/-- Real powers of density matrices are positive semidefinite. -/
theorem rpowMatrix_posSemidef (ρ : State a) (s : ℝ) :
    (CFC.rpow ρ.matrix s).PosSemidef :=
  QIT.renyi_cMatrix_rpow_posSemidef ρ.matrix s



/-- The positive semidefinite inner operator
`σ^((1-α)/(2α)) ρ σ^((1-α)/(2α))` appearing in the sandwiched Renyi
divergence. -/
def sandwichedRenyiInner (ρ σ : State a) (α : ℝ) : CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ.matrix s
  C * ρ.matrix * C

/-- The positive-reference inner operator
`σ^((1-α)/(2α)) ρ σ^((1-α)/(2α))` for a non-normalized matrix reference. -/
def sandwichedRenyiReferenceInner (ρ : State a) (σ : CMatrix a) (α : ℝ) :
    CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ s
  C * ρ.matrix * C

/-- Matrix-level sandwiched Renyi `Q` functional
`Q_α(ρ, σ) = Tr[(σ^r ρ σ^r)^α]`, `r = (1 - α) / (2α)`.

Unlike `sandwichedRenyi`, this helper is intentionally stated at the matrix
level and only uses positive matrix powers in the low-`α` range
`1 / 2 < α < 1`.  The PSD witnesses document the intended domain; the
definition itself is proof-irrelevant and keeps the trace-power expression
available for singular Stinespring lifts. -/
def sandwichedRenyiQ
    (ρ σ : CMatrix a) (_hρ : ρ.PosSemidef) (_hσ : σ.PosSemidef)
    (α : ℝ) : ℝ :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ s
  (CFC.rpow (C * ρ * C) α).trace.re

/-- The sandwiched Renyi inner operator is positive semidefinite. -/
theorem sandwichedRenyiInner_posSemidef (ρ σ : State a) (α : ℝ) :
    (sandwichedRenyiInner ρ σ α).PosSemidef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ.matrix s
  have hC : C.PosSemidef := by
    simpa [C] using σ.rpowMatrix_posSemidef s
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ.matrix * C).PosSemidef :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same ρ.pos C
  rw [hCstar] at hinner
  simpa [sandwichedRenyiInner, s, C] using hinner

/-- The matrix-reference sandwiched Renyi inner operator is positive
semidefinite whenever the reference matrix is PSD. -/
theorem sandwichedRenyiReferenceInner_posSemidef
    (ρ : State a) {σ : CMatrix a} (_hσ : σ.PosSemidef) (α : ℝ) :
    (sandwichedRenyiReferenceInner ρ σ α).PosSemidef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hC : C.PosSemidef := by
    simpa [C] using QIT.renyi_cMatrix_rpow_posSemidef σ s
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ.matrix * C).PosSemidef :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same ρ.pos C
  rw [hCstar] at hinner
  simpa [sandwichedRenyiReferenceInner, s, C] using hinner



























































end State

end

end QIT


