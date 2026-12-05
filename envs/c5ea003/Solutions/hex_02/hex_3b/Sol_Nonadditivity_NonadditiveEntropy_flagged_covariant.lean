-- Prove2me | solution 1 for Nonadditivity.NonadditiveEntropy.flagged_covariant
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:13:58.031642+00:00
-- url     : https://prove2.me/submissions/2a1c4ef1-bf00-40b2-b549-33bdb029ba70

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_d8.hex_43.Def_CapacityGap_NonadditiveEntropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Equality of the one-use Holevo and minimum-output-entropy gaps for the
Nonadditive pair itself, including both of its classical output records. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]







private theorem selector_displacement (f : F) (U : unitary (Matrix d d ℂ)) :
    (selector (ι := d) f)ᴴ * (U : Matrix d d ℂ) =
      ((1 : Matrix F F ℂ) ⊗ₖ (U : Matrix d d ℂ)) * (selector (ι := d) f)ᴴ := by
  ext ⟨z,i⟩ j : 1
  by_cases hz : z = f
  · subst z
    simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  · simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      hz]











variable {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)







end Nonadditivity.NonadditiveEntropy

end

/-! Equality of the one-use Holevo and minimum-output-entropy gaps for the
Nonadditive pair itself, including both of its classical output records. -/


open Nonadditivity
open Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]

omit [Fintype G] in
theorem solution (B : ErrorBasis d G) (comm : CommutesUpToPhase B)
    (w : k → ℝ) (hw : ∀ i, 0 ≤ w i) (wsum : ∑ i, w i = 1) (noise : k → G) (flag : k → F) :
    Covariant (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag) B (flaggedAction F B) := by
  intro a i
  obtain ⟨c, hc, eq⟩ := comm (noise i) a
  refine ⟨c, hc, ?_⟩
  let E := (selector (ι := d) (flag i))ᴴ
  let q : ℂ := Real.sqrt (w i)
  have kt : (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag).kraus i =
      q • (E * (B.U (noise i) : Matrix d d ℂ)) := Matrix.mul_smul _ _ _
  have shift : E * (B.U a : Matrix d d ℂ) =
      (flaggedAction F B a : Matrix (F × d) (F × d) ℂ) * E := selector_displacement _ _
  rw [kt, Matrix.smul_mul, Matrix.mul_assoc, eq, Matrix.mul_smul, ← Matrix.mul_assoc, shift,
    Matrix.mul_assoc, Matrix.mul_smul, smul_comm]
