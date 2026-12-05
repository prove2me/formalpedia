-- Prove2me | Definitions.hex_33.hex_94.Def_CapacityGap_OneShotConcentration
-- name    : CapacityGap_OneShotConcentration
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:07.114653+00:00
-- url     : https://prove2.me/theorems/33945c4b-ba5f-5ebd-937b-45960e6b1e64
-- title:
--   The lower tail of the number of retained coordinates under the actual
-- statement:
--   The lower tail of the number of retained coordinates under the actual
--   Bernoulli mask weights, in finite-sum form for the decoding bound.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotConcentration.lean

import Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The lower tail of the number of retained coordinates under the actual
Bernoulli mask weights, in finite-sum form for the decoding bound. -/
noncomputable section
namespace Nonadditivity.OneShot
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal

def retained {m : ℕ} (b : Fin m → Bool) : ℕ := (univ.filter (fun i => b i)).card





end Nonadditivity.OneShot


