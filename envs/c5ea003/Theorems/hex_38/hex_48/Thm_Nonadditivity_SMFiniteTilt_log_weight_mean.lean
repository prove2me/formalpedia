-- Prove2me | Theorems.hex_38.hex_48.Thm_Nonadditivity_SMFiniteTilt_log_weight_mean
-- name    : Nonadditivity.SMFiniteTilt.log_weight_mean
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:25:00.153965+00:00
-- url     : https://prove2.me/theorems/38480e9e-cf09-547a-ad10-8bc9ed8ff24e
-- title:
--   The expected logarithmic weight uses only the one-coordinate marginals
-- statement:
--   The expected logarithmic weight uses only the one-coordinate marginals.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltLaw.lean#L14-L45

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Normalization and single-coordinate marginals of the collision law.
All inverses below use the positive support of the reference state. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem Nonadditivity.SMFiniteTilt.log_weight_mean (μ : V → ℝ) (G : Fin m → ℝ) {K η : ℝ}
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η < 1) (mass : ∑ y, μ y = 1)
    (marginal : ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j / p) :
    ∑ y, μ y * Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      Real.log 2 * ∑ j, gain p η K⁻¹ (G j) := by sorry
