-- Prove2me | Theorems.hex_aa.hex_3a.Thm_Nonadditivity_DeterministicCatalogue_wide_row_losses
-- name    : Nonadditivity.DeterministicCatalogue.wide_row_losses
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:15:07.976137+00:00
-- url     : https://prove2.me/theorems/aa3a6d9f-28f7-5424-a9d9-a42ce74c6745
-- title:
--   The list size and discarded irregular blocks each cost at most one
-- statement:
--   The list size and discarded irregular blocks each cost at most one
--   thousandth of a bit per coordinate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueWideBudget.lean#L12-L96

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_b2.hex_d8.Def_CapacityGap_CurrentWeightedNet
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

theorem Nonadditivity.DeterministicCatalogue.wide_row_losses (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    (Real.logb 2 (1+(m:ℝ)*Real.logb 2 p)+Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m ≤ 0.001 ∧
    (200/Real.sqrt m+10^6/((15/Q.L)*m))*Real.logb 2 p ≤ 0.001 := by sorry
