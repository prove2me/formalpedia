-- Prove2me | Theorems.hex_8a.hex_7b.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_Sector_leftTensor_eq_extension
-- name    : OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftTensor_eq_extension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-07T07:22:05.006182+00:00
-- url     : https://prove2.me/theorems/8a7ba867-c0e1-4caf-b41f-266a5d862e3c
-- title:
--   The left sector is the zero extension of ordinary convolution
-- statement:
--   Let $K$ be an algebraically closed field and $a,h\in\mathbb N$. Let $C(a,h)$ be the coefficient tensor of multiplying polynomials with $a$ and $h$ coefficients. The left-sector tensor satisfies
--   \[
--   L_{a,h}=\operatorname{extend}_{\mathrm{id},\iota_Y^{\mathrm L},\iota_Z^{\mathrm L}}C(a,h),
--   \]
--   where the two left-sector embeddings are the defined inclusions into the ambient convolution coordinates, and extension is zero outside their ranges. This identifies the entire left branch, not merely its pullback.
-- source:
--   https://prove2.me/submissions/facf5b05-d302-42c1-a107-8ff40a0c2134; OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftTensor_eq_extension, lines 16549-16565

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
import Definitions.hex_37.hex_65.Def_OAI429_GenericConvolution
import Definitions.hex_7e.hex_bd.Def_OAI429_GenericRank
import Definitions.hex_59.hex_43.Def_OAI429_GenericSectorAlgebra
import Definitions.hex_39.hex_63.Def_OAI429_GenericSectorBranches
import Theorems.hex_d7.hex_06.Thm_OAI_MatrixMultiplication_AuxiliarySeparation_tensor_eq_extendByZero_pullback
import Definitions.hex_51.hex_35.Def_mme_omega

set_option autoImplicit false
set_option linter.all false
open scoped Classical

theorem OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftTensor_eq_extension.{u_1} :
    ∀ {K : Type u_1} [inst : Field K] [IsAlgClosed K] (a h : ℕ),
  Eq.{u_1 + 1} (α :=
    OAI.MatrixMultiplication.Foundation.Tensor K (Fin a)
      (OAI.MatrixMultiplication.AuxiliarySeparation.Sector.YIndex a h)
      (OAI.MatrixMultiplication.AuxiliarySeparation.Sector.ZIndex a h))
    (OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftTensor a h)
    (OAI.MatrixMultiplication.Foundation.Tensor.restrict (fun (x i : Fin a) => if i = x then 1 else 0)
      (fun (y : OAI.MatrixMultiplication.AuxiliarySeparation.Sector.YIndex a h) (r : Fin h) =>
        if OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftY a h r = y then 1 else 0)
      (fun (z : OAI.MatrixMultiplication.AuxiliarySeparation.Sector.ZIndex a h) (s : Fin (a + h - 1)) =>
        if OAI.MatrixMultiplication.AuxiliarySeparation.Sector.leftZ a h s = z then 1 else 0)
      (OAI.MatrixMultiplication.AuxiliarySeparation.convolution a h))
:= by sorry
