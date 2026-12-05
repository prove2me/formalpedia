-- Prove2me | Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
-- name    : QIT_Information_Entropy_Entropy
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:03:50.762735+00:00
-- url     : https://prove2.me/theorems/d52cd262-24e3-5681-8f25-50ec61656e48
-- title:
--   Quantum entropy
-- statement:
--   Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
--   entropy, and conditional mutual information. The trace norm is defined in
--   `QIT.States.TraceNorm.Distance`. Entropy is defined via the
--   eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
--   boundary. Relative entropy is exposed in bits, matching the base-2 entropy
--   convention used by conditional entropy and conditional mutual information.
--   The source definitions are registered from [Tomamichel2015FiniteResources,
--   renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
--   [SutterFawziRenner2015Recovery, universalRecMap.tex:166-169]. ## Order-theoretic logarithm transport
--
--   Supremum/infimum transport lemmas for `log2` and positive scaling on the
--   real line, consumed by the smooth-entropy endpoint characterizations.
--
--   log base 2. x log_2 x with the 0 log 0 := 0 convention. The eigenvalues of a Hermitian matrix, packaged as a real multiset (indexed by the underlying finite label type, multiplicities included).
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/Entropy.lean

import Definitions.hex_43.hex_9b.Def_QIT_States_Topology
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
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
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

noncomputable local instance matrixCStarAlgebra {n : Type u} [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

noncomputable local instance matrixNormalCFC {n : Type u} [Fintype n] [DecidableEq n] :
    ContinuousFunctionalCalculus ℂ (Matrix n n ℂ) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus



/-- log base 2. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- x log_2 x with the 0 log 0 := 0 convention. -/
def xlog2 (x : ℝ) : ℝ := if x = 0 then 0 else x * log2 x

/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport

/-- The eigenvalues of a Hermitian matrix, packaged as a real multiset
(indexed by the underlying finite label type, multiplicities included). -/
def eigenvalueMultiset {n : Type u} [Fintype n] [DecidableEq n]
    {M : CMatrix n} (hM : M.IsHermitian) : Multiset ℝ :=
  Multiset.map hM.eigenvalues Finset.univ.val

namespace State

/-- Von Neumann entropy S(ρ) = -Σ λᵢ log₂ λᵢ over the eigenvalues of ρ,
with 0 log 0 := 0. -/
def vonNeumann (ρ : State a) : ℝ :=
  -(Finset.univ.sum fun i => xlog2 ((ρ.pos.isHermitian).eigenvalues i))



 noncomputable def entropyCfcScalar (x : ℝ) : ℝ :=
  -(x * Real.log x / Real.log 2)

 noncomputable def entropyCfcComplex (z : ℂ) : ℂ :=
  (QIT.State.entropyCfcScalar z.re : ℂ)























/-- The natural log of a positive-definite matrix via continuous functional
calculus. Requires `PosDef` (invertible, strictly positive spectrum) so that
`Real.log` is continuous on the spectrum. -/
def psdLog (M : CMatrix a) (_hM : M.PosDef) : CMatrix a :=
  cfc Real.log M







variable {b : Type v} [Fintype b] [DecidableEq b]

/-- Conditional von Neumann entropy `H(A|B)_ρ = H(AB)_ρ - H(B)_ρ`. -/
def conditionalEntropy (ρ : State (Prod a b)) : ℝ :=
  vonNeumann ρ - vonNeumann ρ.marginalB

@[simp]
theorem conditionalEntropy_eq (ρ : State (Prod a b)) :
    ρ.conditionalEntropy = vonNeumann ρ - vonNeumann ρ.marginalB := rfl



variable {c : Type w} [Fintype c] [DecidableEq c]

/-- Conditional mutual information
`I(A:C|B)_ρ = H(AB)_ρ + H(BC)_ρ - H(B)_ρ - H(ABC)_ρ`
for a left-associated tripartite state `ρ : State ((A × B) × C)`. -/
def condMutualInfo (ρ : State (Prod (Prod a b) c)) : ℝ :=
  vonNeumann ρ.marginalAB + vonNeumann ρ.marginalBC
    - vonNeumann ρ.marginalBOfABC - vonNeumann ρ

@[simp]
theorem condMutualInfo_eq (ρ : State (Prod (Prod a b) c)) :
    ρ.condMutualInfo =
      vonNeumann ρ.marginalAB + vonNeumann ρ.marginalBC
        - vonNeumann ρ.marginalBOfABC - vonNeumann ρ := rfl











end State

/-- Quantum mutual information I(X;B) of a bipartite state. -/
def mutualInformation {ι : Type u} {α : Type v} [Fintype ι] [Fintype α]
    [DecidableEq α] [DecidableEq ι] (ρ : State (Prod ι α)) : ℝ :=
  State.vonNeumann ρ.marginalA + State.vonNeumann ρ.marginalB
    - State.vonNeumann ρ

namespace State



end State

end

end QIT


