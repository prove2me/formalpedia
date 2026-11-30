-- Prove2me | Theorems.hex_11.hex_ef.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_Character_value_coefficient_le
-- name    : OAI.MatrixMultiplication.AuxiliarySeparation.Character.value_coefficient_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-07T07:18:45.71+00:00
-- url     : https://prove2.me/theorems/11efb185-0767-4848-9d0b-5d87817176cd
-- title:
--   A polynomial tensor coefficient is bounded by interpolation values
-- statement:
--   Let $K$ be an infinite field, $\chi$ a tensor character, and $P$ a tensor on finite coordinate sets with entries in $K[t]$. Suppose every entry has degree at most $D$. For any natural coefficient index $d$, let $t_0,\ldots,t_D$ be the distinct nonzero nodes chosen by the interpolation construction. Then
--   \[
--   \chi([t^d]P)\le\sum_{i=0}^{D}\chi(P(t_i)).
--   \]
--   This makes coefficient extraction compatible with character bounds without any continuity assumption.
-- source:
--   https://prove2.me/submissions/facf5b05-d302-42c1-a107-8ff40a0c2134; OAI.MatrixMultiplication.AuxiliarySeparation.Character.value_coefficient_le, lines 9730-9750

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AddTorsor.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_b2.hex_21.Def_OAI429_GenericCharacterCore
import Definitions.hex_c5.hex_4b.Def_OAI429_GenericNonzeroInterpolation
import Definitions.hex_7e.hex_bd.Def_OAI429_GenericRank
import Theorems.hex_f2.hex_0d.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_Character_value_scale_le
import Theorems.hex_9c.hex_49.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_Character_value_sum_le
import Definitions.hex_51.hex_35.Def_mme_omega

set_option autoImplicit false
set_option linter.all false
open scoped Classical

theorem OAI.MatrixMultiplication.AuxiliarySeparation.Character.value_coefficient_le.{u_1} :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : Infinite K] (χ : OAI.MatrixMultiplication.AuxiliarySeparation.Character K)
  {X Y Z : Type} [inst_2 : Fintype X] [inst_3 : Fintype Y] [inst_4 : Fintype Z]
  (P : OAI.MatrixMultiplication.Foundation.Tensor (Polynomial K) X Y Z) (d D : ℕ),
  (∀ (x : X) (y : Y) (z : Z), (P x y z).degree ≤ ↑D) →
    (χ.value (X := X) (Y := Y) (Z := Z) fun (x : X) (y : Y) (z : Z) => (P x y z).coeff d) ≤
      ∑ i : Fin (D + 1),
        χ.value (X := X) (Y := Y) (Z := Z) fun (x : X) (y : Y) (z : Z) =>
          Polynomial.eval (OAI.MatrixMultiplication.AuxiliarySeparation.interpolationNode D i) (P x y z)
:= by sorry
