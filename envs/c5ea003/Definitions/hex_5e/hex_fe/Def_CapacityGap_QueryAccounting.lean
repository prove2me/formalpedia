-- Prove2me | Definitions.hex_5e.hex_fe.Def_CapacityGap_QueryAccounting
-- name    : CapacityGap_QueryAccounting
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:39.11494+00:00
-- url     : https://prove2.me/theorems/5efe376a-99c9-5843-860b-01599c995bc6
-- title:
--   Unnormalized eligible-query accounting for the later sprinkling step
-- statement:
--   Unnormalized eligible-query accounting for the later sprinkling step.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryAccounting.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_98.hex_f6.Def_CapacityGap_MaskCounts
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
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
noncomputable section
namespace Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

def average (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :=
  mean (fun b => mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i) t) l











end Nonadditivity.QueryAccounting


