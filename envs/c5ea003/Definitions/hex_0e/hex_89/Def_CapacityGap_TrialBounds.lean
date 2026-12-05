-- Prove2me | Definitions.hex_0e.hex_89.Def_CapacityGap_TrialBounds
-- name    : CapacityGap_TrialBounds
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:13.341039+00:00
-- url     : https://prove2.me/theorems/0e893a8c-4257-5e0f-89a6-a802d1a11f3f
-- title:
--   Normalized entropy gain and memory for a completed mask and its independent restoration
-- statement:
--   Normalized entropy gain and memory for a completed mask and its independent restoration.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/TrialBounds.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e9.hex_67.Def_CapacityGap_RegularMasks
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

/-! Normalized entropy gain and memory for a completed mask and its independent restoration. -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks Finset
open scoped Classical
variable {N : ℕ}
local notation "Mask" => Fin N → Bool









def gain (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (l t : ℝ) :=
  joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b)))/(N:ℝ)
def memory (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (L l : ℝ) :=
  mean (fun b => (C b).card*L-2*f (bits (C b))) l/(N:ℝ)

end Nonadditivity.TrialBounds


