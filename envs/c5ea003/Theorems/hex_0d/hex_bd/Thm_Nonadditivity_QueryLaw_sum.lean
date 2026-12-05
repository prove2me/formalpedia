-- Prove2me | Theorems.hex_0d.hex_bd.Thm_Nonadditivity_QueryLaw_sum
-- name    : Nonadditivity.QueryLaw.sum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:06.107791+00:00
-- url     : https://prove2.me/theorems/0dbdc034-75e0-5420-a6dc-4238b5434dba
-- title:
--   Summing a test function against the finite query-row law gives the corresponding mask average divided by the total coordinate count
-- statement:
--   Summing a test function against the finite query-row law gives the corresponding mask average divided by the total coordinate count.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryLaw.lean#L19-L40

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/

open Nonadditivity
open Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool

theorem Nonadditivity.QueryLaw.sum (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :
    (∑ a : Row C,weight C l t a*f a.1 a.2.1 a.2.2.val) = average C l t f/(m:ℝ) := by sorry
