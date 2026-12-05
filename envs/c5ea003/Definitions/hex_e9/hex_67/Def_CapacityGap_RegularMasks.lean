-- Prove2me | Definitions.hex_e9.hex_67.Def_CapacityGap_RegularMasks
-- name    : CapacityGap_RegularMasks
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:42.454558+00:00
-- url     : https://prove2.me/theorems/e967c7cc-e012-52fc-a386-3ca4adf8e1c4
-- title:
--   The proportion of exceptional blocks is controlled by one-block
-- statement:
--   The proportion of exceptional blocks is controlled by one-block
--   Bernoulli variances, even when the number of channel uses is unbounded.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RegularMasks.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_98.hex_f6.Def_CapacityGap_MaskCounts
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The proportion of exceptional blocks is controlled by one-block
Bernoulli variances, even when the number of channel uses is unbounded. -/
noncomputable section
namespace Nonadditivity.RegularMasks
open MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def flip (b : Mask) : Mask := fun i => !(b i)
def query (b c : Mask) := flip (joinMask b c)
def added (b c : Mask) := flip (joinMask b (flip c))







def color (b c : Mask) : Fin m → Fin 4 := fun i => if b i then 0 else if c i then 1 else 2







def joint (l t : ℝ) (f : Mask → Mask → ℝ) := mean (fun b => mean (f b) t) l







end Nonadditivity.RegularMasks


