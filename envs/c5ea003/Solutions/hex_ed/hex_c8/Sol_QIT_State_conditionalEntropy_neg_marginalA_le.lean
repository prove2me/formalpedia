-- Prove2me | solution 1 for QIT.State.conditionalEntropy_neg_marginalA_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:29.793959+00:00
-- url     : https://prove2.me/submissions/4537678b-544d-4fac-aa4a-f371664d0cff

import Definitions.hex_05.hex_59.Def_QIT_Information_AlickiFannesWinter
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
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
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_ee.hex_1b.Thm_QIT_State_condMutualInfo_nonneg
import Theorems.hex_c1.hex_89.Thm_QIT_State_pureVector_marginalA_vonNeumann_eq_marginalB
import Theorems.hex_10.hex_a8.Thm_QIT_State_vonNeumann_le_log_card
import Theorems.hex_de.hex_5d.Thm_QIT_State_vonNeumann_nonneg

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Pure vectors and rank-one states

Rank-one vector kernels provide pure-state infrastructure for the purification
route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
[Gour2024Resources, BookQRT.tex:2051-2069].
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

variable {a : Type u}









variable [Fintype a]







variable [DecidableEq a]



namespace PureVector

variable (ψ : PureVector a)

















/-- Relabeling a pure vector and then forming its state agrees with relabeling
the associated rank-one state. -/
theorem reindex_state {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) :
    (ψ.reindex e).state = ψ.state.reindex e := by
  apply State.ext
  ext i j
  simp [State.reindex, PureVector.state, rankOneMatrix_apply]

variable {b : Type v} [Fintype b] [DecidableEq b]

















end PureVector







end

end QIT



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

section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



namespace State







































variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]













/-- The von Neumann entropy of a one-dimensional (`PUnit`) state is zero. -/
theorem vonNeumann_punit_eq_zero (ρ : State PUnit.{u + 1}) :
    ρ.vonNeumann = 0 := by
  exact le_antisymm (by simpa [log2] using vonNeumann_le_log_card ρ) (vonNeumann_nonneg ρ)

end State



namespace State



end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Canonical purification

The canonical purification of a density state built from its positive
semidefinite square root and a maximally entangled vector, following the
canonical square-root construction registered from [Wilde2011Qst,
qit-notes.tex:10238-10290] and [Gour2024Resources, BookQRT.tex:2051-2069].
The reference system is the first factor of `Prod a a`, traced out by
`partialTraceA`, matching the convention in `QIT.States.Purification.Predicate`.
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State







/-- The canonical purification purifies `ρ`. -/
theorem canonicalPurification_purifies (ρ : State a) :
    ρ.canonicalPurification.Purifies ρ := by
  rw [PureVector.purifies_iff, PureVector.state_matrix]
  exact canonicalPurification_matrix ρ



end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Alicki--Fannes--Winter continuity

This module contains the scalar entropy terms and finite-dimensional
conditional-entropy continuity theorem used by the
Alicki--Fannes--Winter bound.  The public theorem is source-shaped around the
normalized trace distance `1/2 ‖ρ - σ‖₁` and the modulus
`2 ε log₂ |A| + (1 + ε) h₂(ε / (1 + ε))`.
-/

section

namespace QIT

open Filter
open scoped ComplexOrder MatrixOrder NNReal

universe u v

noncomputable section



namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]

private def punitProdEquiv (α : Type v) : α ≃ Prod PUnit.{1} α where
  toFun x := (PUnit.unit, x)
  invFun x := x.2
  left_inv := by intro x; rfl
  right_inv := by rintro ⟨⟨⟩, x⟩; rfl

/-- The von Neumann entropy of a finite-dimensional pure state is zero. -/
theorem pureVector_vonNeumann_eq_zero
    {α : Type v} [Fintype α] [DecidableEq α] (Ψ : PureVector α) :
    Ψ.state.vonNeumann = 0 := by
  let Φ : PureVector (Prod PUnit.{1} α) := Ψ.reindex (punitProdEquiv α)
  have hmargA : Φ.state.marginalA.vonNeumann = 0 :=
    vonNeumann_punit_eq_zero Φ.state.marginalA
  have hmargB : Φ.state.marginalB = Ψ.state := by
    apply State.ext
    ext i j
    simp [Φ, State.marginalB, punitProdEquiv, QIT.partialTraceA]
  have hdual := pureVector_marginalA_vonNeumann_eq_marginalB Φ
  rw [hmargA, hmargB] at hdual
  exact hdual.symm

private def assocLeftEquiv (a : Type u) (b : Type v) (c : Type*) :
    Prod (Prod a b) c ≃ Prod a (Prod b c) where
  toFun x := (x.1.1, (x.1.2, x.2))
  invFun x := ((x.1, x.2.1), x.2.2)
  left_inv := by rintro ⟨⟨x, y⟩, z⟩; rfl
  right_inv := by rintro ⟨x, y, z⟩; rfl

private theorem pureVector_marginalBC_vonNeumann_eq_marginalA
    {c : Type*} [Fintype c] [DecidableEq c]
    (Ψ : PureVector (Prod (Prod a b) c)) :
    Ψ.state.marginalBC.vonNeumann = Ψ.state.marginalA.marginalA.vonNeumann := by
  let Φ : PureVector (Prod a (Prod b c)) := Ψ.reindex (assocLeftEquiv a b c)
  have hA : Φ.state.marginalA = Ψ.state.marginalA.marginalA := by
    apply State.ext
    ext i j
    simp [Φ, assocLeftEquiv, PureVector.reindex_state, State.reindex,
      State.marginalA, QIT.partialTraceB, Fintype.sum_prod_type]
  have hB : Φ.state.marginalB = Ψ.state.marginalBC := by
    apply State.ext
    ext i j
    simp [Φ, assocLeftEquiv, PureVector.reindex_state, State.reindex,
      State.marginalB, State.marginalBC, QIT.partialTraceA]
  have hdual := pureVector_marginalA_vonNeumann_eq_marginalB Φ
  rw [hA, hB] at hdual
  exact hdual.symm





























end State









































namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]









end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Alicki--Fannes--Winter continuity

This module contains the scalar entropy terms and finite-dimensional
conditional-entropy continuity theorem used by the
Alicki--Fannes--Winter bound.  The public theorem is source-shaped around the
normalized trace distance `1/2 ‖ρ - σ‖₁` and the modulus
`2 ε log₂ |A| + (1 + ε) h₂(ε / (1 + ε))`.
-/



open QIT

open Filter
open scoped ComplexOrder MatrixOrder NNReal

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]

theorem solution (τ : State (Prod a b)) :
    -τ.marginalA.vonNeumann ≤ τ.conditionalEntropy := by
  let Ψ₀ : PureVector (Prod (Prod a b) (Prod a b)) :=
    τ.canonicalPurification.reindex (Equiv.prodComm (Prod a b) (Prod a b))
  have hAB : Ψ₀.state.marginalA = τ := by
    apply State.ext
    simpa [Ψ₀, State.marginalA, State.marginalB, PureVector.reindex_state,
      State.reindex, QIT.partialTraceA, QIT.partialTraceB,
      PureVector.state_matrix, rankOneMatrix_apply] using
      τ.canonicalPurification_purifies
  have hB : Ψ₀.state.marginalBOfABC = τ.marginalB := by
    rw [State.marginalBOfABC_eq, State.marginalAB_eq_marginalA, hAB]
  have hA : Ψ₀.state.marginalA.marginalA = τ.marginalA := by
    rw [hAB]
  have hwhole : Ψ₀.state.vonNeumann = 0 := pureVector_vonNeumann_eq_zero Ψ₀
  have hBC :
      Ψ₀.state.marginalBC.vonNeumann = τ.marginalA.vonNeumann := by
    rw [pureVector_marginalBC_vonNeumann_eq_marginalA Ψ₀, hA]
  have hssa := State.condMutualInfo_nonneg (ρ := Ψ₀.state)
  rw [State.condMutualInfo_eq, State.marginalAB_eq_marginalA, hAB, hB, hBC, hwhole] at hssa
  rw [conditionalEntropy_eq]
  linarith
