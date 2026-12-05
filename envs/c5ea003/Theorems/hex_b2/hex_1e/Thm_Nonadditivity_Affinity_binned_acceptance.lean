-- Prove2me | Theorems.hex_b2.hex_1e.Thm_Nonadditivity_Affinity_binned_acceptance
-- name    : Nonadditivity.Affinity.binned_acceptance
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:59:45.216604+00:00
-- url     : https://prove2.me/theorems/b21e0400-b4a8-5e57-8ae4-9223e172ceaf
-- title:
--   Noncommuting eigenwindows preserve acceptance to within twice the
-- statement:
--   Noncommuting eigenwindows preserve acceptance to within twice the
--   spectral-pair disagreement probability. Null eigenvalues need no bin.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WindowTests.lean#L184-L208

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_30.hex_84.Def_CapacityGap_WindowTests
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem Nonadditivity.Affinity.binned_acceptance (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-2*(1-agreedMass a b τ υ) ≤ (a.matrix * binnedEffect a b τ υ).trace.re := by sorry
