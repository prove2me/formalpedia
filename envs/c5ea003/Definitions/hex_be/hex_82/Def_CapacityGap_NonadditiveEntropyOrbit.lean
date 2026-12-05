-- Prove2me | Definitions.hex_be.hex_82.Def_CapacityGap_NonadditiveEntropyOrbit
-- name    : CapacityGap_NonadditiveEntropyOrbit
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:05:20.362815+00:00
-- url     : https://prove2.me/theorems/be82440b-16d3-511a-b0e8-ae91e86ef40a
-- title:
--   The Holevo quantity and minimum output entropy of a channel covariant
-- statement:
--   The Holevo quantity and minimum output entropy of a channel covariant
--   under a complete orthogonal family of input unitaries.
--
--   A unitary error basis indexed by a finite label set, including its dimension and unnormalized trace inner products. Kraus phases disappear on density matrices. Recording the stronger Kraus-level relation makes covariance of tensor-product channels immediate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveEntropyOrbit.lean

import Definitions.hex_8f.hex_6d.Def_CapacityGap_BellDecode
import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
import Definitions.hex_01.hex_31.Def_QIT_Information_Entropy_EntropyTensorPower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]

/-- A unitary error basis indexed by a finite label set, including its
dimension and unnormalized trace inner products. -/
structure ErrorBasis (d G : Type*) [Fintype d] [DecidableEq d] [DecidableEq G] where
  U : G → unitary (Matrix d d ℂ)
  index : d × d ≃ G
  orth : ∀ a b, ((U a : Matrix d d ℂ)ᴴ * (U b : Matrix d d ℂ)).trace =
    if a = b then (Fintype.card d : ℂ) else 0

namespace ErrorBasis





def tensor (B : ErrorBasis d G) (C : ErrorBasis e H) : ErrorBasis (d × e) (G × H) where
  U a := BellTensor.tensorUnitary (B.U a.1) (C.U a.2)
  index := (Equiv.prodProdProdComm d e d e).trans (B.index.prodCongr C.index)
  orth := by
    rintro ⟨a,b⟩ ⟨c,f⟩
    change (((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ))ᴴ *
      ((B.U c : Matrix d d ℂ) ⊗ₖ (C.U f : Matrix e e ℂ))).trace = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      B.orth, C.orth]
    by_cases h : a = c <;> by_cases h' : b = f <;> simp [h, h']

def conjugate (B : ErrorBasis d G) : ErrorBasis d G where
  U a := BellOutput.conjugateUnitary (B.U a)
  index := B.index
  orth := by
    intro a b
    have h := congrArg (starRingEnd ℂ) (B.orth a b)
    simpa [BellOutput.conjugateUnitary, Matrix.trace, Matrix.mul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, map_sum, apply_ite, mul_comm] using h

end ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]

/-- Kraus phases disappear on density matrices. Recording the stronger
Kraus-level relation makes covariance of tensor-product channels immediate. -/
def Covariant (T : KrausChannel d o k) (B : ErrorBasis d G) (V : G → unitary (Matrix o o ℂ)) :=
  ∀ a i, ∃ c : ℂ, Complex.normSq c = 1 ∧
    T.kraus i * (B.U a : Matrix d d ℂ) = c • ((V a : Matrix o o ℂ) * T.kraus i)





end Nonadditivity.NonadditiveEntropy


