-- Prove2me | Theorems.hex_14.hex_e9.Thm_Nonadditivity_QueryAccounting_thinning
-- name    : Nonadditivity.QueryAccounting.thinning
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:03.734383+00:00
-- url     : https://prove2.me/theorems/14e97c0e-c2bf-59bf-bd3b-ce5ab3611d38
-- title:
--   Thinning (Query Accounting)
-- statement:
--   Averaging a function of the original mask and queried coordinate removes the independent thinning mask and supplies a factor of its omission probability.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryAccounting.lean#L14-L43

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_5e.hex_fe.Def_CapacityGap_QueryAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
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

/-! Unnormalized eligible-query accounting for the later sprinkling step. -/

open Nonadditivity
open Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

theorem Nonadditivity.QueryAccounting.thinning (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Fin m → ℝ) :
    average C l t (fun b _ i => f b i) =
      (1-t)*mean (fun b => ∑ i, if i∈C b then 0 else f b i) l := by sorry
