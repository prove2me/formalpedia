-- Prove2me | Definitions.hex_51.hex_83.Def_QIT_Information_Renyi_FrankLieb_Variational
-- name    : QIT_Information_Renyi_FrankLieb_Variational
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:05:41.616965+00:00
-- url     : https://prove2.me/theorems/5183dbb0-ac16-57ee-a361-c04b5fd7381e
-- title:
--   Frank--Lieb variational representation
-- statement:
--   Epstein/Frank--Lieb variational objectives and value-set machinery for the
--   low-alpha sandwiched Renyi route.
--
--   Rank-one PSD tensor weight obtained by vectorizing the fixed matrix in an Epstein trace term. Entrywise complex conjugation as a real star-algebra equivalence on complex matrices. Binary convex combination of complex matrices, with real weights coerced to complex scalars.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/Variational.lean

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
import Definitions.hex_38.hex_5f.Def_QIT_States_TraceNorm_Audenaert
import Definitions.hex_51.hex_a6.Def_QIT_Util_CMatrixCLM
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

/-- Rank-one PSD tensor weight obtained by vectorizing the fixed matrix in an
Epstein trace term. -/
def cMatrixVecWeight (K : CMatrix a) : CMatrix (a × a) :=
  rankOneMatrix (fun p : a × a => K p.1 p.2)







/-- Entrywise complex conjugation as a real star-algebra equivalence on
complex matrices. -/
def cMatrixConjStarAlgEquiv : CMatrix a ≃⋆ₐ[ℝ] CMatrix a :=
  StarAlgEquiv.ofAlgEquiv (AlgEquiv.mapMatrix (Complex.conjAe)) (by
    intro A
    ext i j
    simp)








/-- Binary convex combination of complex matrices, with real weights coerced
to complex scalars. -/
def cMatrixConvexCombination (t : ℝ) (A B : CMatrix a) : CMatrix a :=
  ((t : ℂ) • A) + (((1 - t : ℝ) : ℂ) • B)

omit [Fintype a] [DecidableEq a] in
@[simp]
theorem cMatrixConvexCombination_apply
    (t : ℝ) (A B : CMatrix a) (i j : a) :
    cMatrixConvexCombination t A B i j =
      (t : ℂ) * A i j + ((1 - t : ℝ) : ℂ) * B i j := by
  simp [cMatrixConvexCombination]



omit [Fintype a] [DecidableEq a] in
/-- Positive semidefiniteness is preserved by complex scalar multiplication
by a nonnegative real scalar. -/
theorem posSemidef_complex_smul_of_real_nonneg
    {A : CMatrix a} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (((t : ℂ) • A) : CMatrix a).PosSemidef := by
  have htC : (0 : ℂ) ≤ (t : ℂ) := by
    exact_mod_cast ht
  exact Matrix.PosSemidef.smul hA htC

omit [Fintype a] [DecidableEq a] in
/-- PSD matrices are closed under binary convex combinations written with
complex scalar multiplication by real weights. -/
theorem cMatrixConvexCombination_posSemidef
    {A B : CMatrix a} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cMatrixConvexCombination t A B).PosSemidef := by
  unfold cMatrixConvexCombination
  exact Matrix.PosSemidef.add
    (posSemidef_complex_smul_of_real_nonneg hA ht0)
    (posSemidef_complex_smul_of_real_nonneg hB (sub_nonneg.mpr ht1))



/-- PSD identity regularization by the positive part of a real parameter. -/
def cMatrixPSDRegularization (A : CMatrix a) (ε : ℝ) : CMatrix a :=
  A + max ε 0 • (1 : CMatrix a)















/-- Epstein's trace functional primitive
`Tr[(K† σ^c K)^(1/c)]`, written as a real trace.

This is the matrix term appearing in the Frank--Lieb low-`α` proof after
the reverse-Holder reduction.  The unrestricted concavity theorem is the
remaining source theorem; this definition only fixes the local expression
used by its closed helper lemmas. -/
def epsteinTraceTerm (K σ : CMatrix a) (c : ℝ) : ℝ :=
  ((CFC.rpow (star K * CFC.rpow σ c * K) (1 / c)).trace).re

/-- Epstein--Young dual objective for the trace functional
`Tr[(K† σ^c K)^(1/c)]`.

For `0 < c < 1`, the missing unrestricted Frank--Lieb theorem can be routed
through the variational formula saying that the supremum of this objective
over PSD `X` is `epsteinTraceTerm K σ c`; the remaining hard input is Lieb
trace concavity for the first trace term. -/
def epsteinDualObjective (K σ X : CMatrix a) (c : ℝ) : ℝ :=
  (1 / c) * (((star K * CFC.rpow σ c * K) *
    CFC.rpow X (1 - c)).trace).re - ((1 - c) / c) * X.trace.re































end

end QIT


