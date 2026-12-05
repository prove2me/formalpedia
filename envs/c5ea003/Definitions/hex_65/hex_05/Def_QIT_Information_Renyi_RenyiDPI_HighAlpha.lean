-- Prove2me | Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
-- name    : QIT_Information_Renyi_RenyiDPI_HighAlpha
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:05:38.274667+00:00
-- url     : https://prove2.me/theorems/6505bed3-10a1-51a8-97c8-9e68726f1cae
-- title:
--   High-alpha sandwiched Renyi DPI support
-- statement:
--   Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
--   DPI reductions.
--
--   The single-outcome POVM with effect `1`, used as the terminal/discard measurement channel in finite dimension. The terminal measurement channel associated with `terminalPOVM`. Stinespring lift of a state through a trace-preserving Kraus family.  For a Kraus realization `K : a → b` and its trace-preserving proof, this is the state on `B × κ` obtained by applying the Stinespring isometry and retaining the environment register. The lifted state is generally not full-rank when the environment is nontrivial; this is why the strict low-`α` route still needs a regularized/support-aware partial-trace theorem rather than the current `State + PosDef` API alone.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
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
import Mathlib.Data.Fintype.EquivFin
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
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement

/-- The single-outcome POVM with effect `1`, used as the terminal/discard
measurement channel in finite dimension. -/
def terminalPOVM (a : Type u) [Fintype a] [DecidableEq a] : POVM PUnit.{1} a where
  effects _ := 1
  pos _ := Matrix.PosSemidef.one
  sum_eq_one := by
    ext i j
    simp

/-- The terminal measurement channel associated with `terminalPOVM`. -/
def terminalMeasureChannel (a : Type u) [Fintype a] [DecidableEq a] : Channel a PUnit.{1} :=
  Channel.measure (terminalPOVM a)



/-- Stinespring lift of a state through a trace-preserving Kraus family.

For a Kraus realization `K : a → b` and its trace-preserving proof, this is the
state on `B × κ` obtained by applying the Stinespring isometry and retaining
the environment register. The lifted state is generally not full-rank when the
environment is nontrivial; this is why the strict low-`α` route still needs a
regularized/support-aware partial-trace theorem rather than the current
`State + PosDef` API alone. -/
def stinespringLiftState {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (ρ : State a) : State (Prod b κ) where
  matrix :=
    (MatrixMap.krausStinespringIsometry K hTP).matrix * ρ.matrix *
      Matrix.conjTranspose (MatrixMap.krausStinespringIsometry K hTP).matrix
  pos := by
    exact ρ.pos.mul_mul_conjTranspose_same
      (MatrixMap.krausStinespringIsometry K hTP).matrix
  trace_eq_one := by
    have hpt :=
      MatrixMap.partialTraceB_krausStinespringIsometry K hTP ρ.matrix
    have htrace := congrArg Matrix.trace hpt
    rw [partialTraceB_trace] at htrace
    rw [htrace, hTP ρ.matrix, ρ.trace_eq_one]









/-- Output-side Holder dual effect for the sandwiched Renyi variational route:
`σ^((1-α)/(2α)) B σ^((1-α)/(2α))`. -/
def sandwichedRenyiHolderDualEffect (σ : State a) (B : CMatrix a) (α : ℝ) :
    CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ.matrix s
  C * B * C

























/-- Input-side Holder witness obtained by pulling an output witness back through
the Kraus adjoint and conjugating by the inverse sandwiched reference factor.

The q-unit-ball estimate for this witness is the remaining noncommutative
operator inequality in the α > 1 Holder route. -/
def sandwichedRenyiKrausAdjointInputWitness
    (σ : State a) (Φ : Channel a b) {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (B : CMatrix b) (α : ℝ) : CMatrix a :=
  let s := (1 - α) / (2 * α)
  let D := CFC.rpow σ.matrix (-s)
  D * MatrixMap.krausAdjoint K
    (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α) * D

/-- Rotated Kraus operators for the sandwiched Renyi Holder route.

For `s = (1 - α) / (2α)`, these are
`(Φσ)^s K σ^{-s}`. Their Heisenberg adjoint is exactly the input-side
Holder witness obtained by transporting an output witness through the channel.
-/
def sandwichedRenyiRotatedKraus
    (σ : State a) (τ : State b) {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (α : ℝ) : κ → Matrix b a ℂ :=
  fun k =>
    let s := (1 - α) / (2 * α)
    CFC.rpow τ.matrix s * K k * CFC.rpow σ.matrix (-s)



/-- Complex-weighted rotated Kraus family for the interpolation proof route.

At a real exponent `s`, this is
`τ^s K σ^{-s}` and therefore specializes to the existing
`sandwichedRenyiRotatedKraus` when `s = (1 - α) / (2α)`. On imaginary boundary
lines the two reference factors are unitary by
`cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero`, providing the
matrix-power endpoint needed for the Riesz-Thorin step. -/
def sandwichedRenyiRotatedKrausComplex
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (z : ℂ) :
    κ → Matrix b a ℂ :=
  fun k =>
    cMatrixPosDefComplexPower τ.matrix hτ z * K k *
      cMatrixPosDefComplexPower σ.matrix hσ (-z)



/-- Analytic weighted map for the Beigi interpolation route.

For a complex strip parameter `z`, this is the source-shaped map
`X ↦ τ^z Φ(σ^{-z} X σ^{-z}) τ^z`.  On the real axis it coincides with the
Kraus map generated by `τ^z K σ^{-z}`, while avoiding the anti-holomorphic
`conjTranspose` dependence that would appear in `MatrixMap.ofKraus` away from
the real axis. -/
def sandwichedRenyiWeightedMapComplex
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (z : ℂ) :
    MatrixMap a b where
  toFun X :=
    let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
    let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
    T * MatrixMap.ofKraus K (S * X * S) * T
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  map_smul' c X := by
    simp [Matrix.mul_assoc]









/-- Scalar trace family built from the source-faithful analytic weighted map.

The paths `Apath` and `Bpath` are the Beigi/Riesz-Thorin input and dual
witness paths.  Keeping them explicit separates the algebraic weighted-map
alignment from the later choice of analytic Schatten-normalizing paths. -/
def sandwichedRenyiWeightedTraceFamily
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b) (z : ℂ) : ℂ :=
  ((sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) * Bpath z).trace























/-- Beigi dual-witness path on the local strip: `B_z = B^(-2qz)`.

With the local convention `z = -w/2`, this is the standard path `B^(qw)`;
at the Holder interpolation point it is exactly `B`. -/
def sandwichedRenyiBeigiDualPath
    (B : CMatrix b) (hB : B.PosDef) (q : ℝ) (z : ℂ) : CMatrix b :=
  cMatrixPosDefComplexPower B hB (-(2 * (q : ℂ) * z))





















/-- Normalized Beigi input path:
`‖A‖_α^(1-(2αz+α)) A^(2αz+α)`.

The scalar normalization is the standard Riesz-Thorin normalization: the path
still hits `A` at the Holder point, while its two boundary norms are scaled by
`‖A‖_α` rather than by `Tr A^α`. -/
def sandwichedRenyiBeigiNormalizedInputPath
    (A : CMatrix a) (hA : A.PosDef) (α : ℝ) (C : ℝ) (z : ℂ) : CMatrix a :=
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)) •
    cMatrixPosDefComplexPower A hA e







section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness











































/-- Affine regularization of a state matrix by a fixed noise state. -/
def regularizedStateMatrix (ρ ω : State a) (ε : ℝ) : CMatrix a :=
  (((1 - ε : ℝ) : ℂ) • ρ.matrix) + (((ε : ℝ) : ℂ) • ω.matrix)

/-- The affine regularization matrix is a normalized state when
`0 ≤ ε ≤ 1`. -/
def regularizedWithState (ρ ω : State a) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : State a where
  matrix := regularizedStateMatrix ρ ω ε
  pos := by
    unfold regularizedStateMatrix
    have hleft : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by
      exact_mod_cast sub_nonneg.mpr hε1
    have hright : (0 : ℂ) ≤ ((ε : ℝ) : ℂ) := by
      exact_mod_cast hε0
    exact Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul ρ.pos hleft)
      (Matrix.PosSemidef.smul ω.pos hright)
  trace_eq_one := by
    unfold regularizedStateMatrix
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.trace_eq_one, ω.trace_eq_one]
    norm_num

@[simp]
theorem regularizedWithState_matrix (ρ ω : State a) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (regularizedWithState ρ ω ε hε0 hε1).matrix =
      regularizedStateMatrix ρ ω ε :=
  rfl





























































































































end State

end

end QIT


