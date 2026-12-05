-- Prove2me | Theorems.hex_67.hex_45.Thm_Nonadditivity_SMFiniteTilt_stationary_ratio_near
-- name    : Nonadditivity.SMFiniteTilt.stationary_ratio_near
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:02.050495+00:00
-- url     : https://prove2.me/theorems/67450b03-b30e-50f0-82b4-ae3f09707f5b
-- title:
--   Evaluating the exact stationary log ratio at η=x/√p
-- statement:
--   Evaluating the exact stationary log ratio at η=x/√p. The conditions
--   η≤x and kη≤x hold for k=floor √p.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltLocal.lean#L11-L60

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite near-contact constants for the original omitted-site tests. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Entropy Affinity Finset
open scoped Matrix MatrixOrder ComplexOrder

theorem Nonadditivity.SMFiniteTilt.stationary_ratio_near {k l x η δ : ℝ} (hk : 0 < k)
    (hl : 1/2 ≤ l) (hl' : l ≤ 0.51) (hx : 0 < x) (hx' : x ≤ 1/8)
    (hη : 0 < η) (ηx : η ≤ x) (kη : k*η ≤ x) (hδ : δ ≤ η*x) :
    k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η))
      ≤ 1+7*x := by sorry
