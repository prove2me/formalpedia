-- Prove2me | Theorems.hex_c8.hex_50.Thm_Nonadditivity_Affinity_binned_local_test
-- name    : Nonadditivity.Affinity.binned_local_test
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:48.084117+00:00
-- url     : https://prove2.me/theorems/c8500840-accb-5f54-8d14-7d4b803a3ca6
-- title:
--   The single-coordinate binary test, with the paper's packing factor
-- statement:
--   The single-coordinate binary test, with the paper's packing factor
--   and the exact disagreement probability under the pair of eigenspaces.
--   The lower endpoints are positive and the log windows have width ω.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WindowTests.lean#L292-L317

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









































open Channels

theorem Nonadditivity.Affinity.binned_local_test {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (z : L → ℝ) (K ω : ℝ)
    (hK : 0 < K) (hz : ∀ l, 0 < z l)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → K*z l ≤ a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → (T.output a).weights j ≤ Real.exp ω*z l) :
    let b := T.output a
    let P := binnedEffect a b τ υ
    0 ≤ P ∧ P ≤ 1 ∧ 1-2*(1-agreedMass a b τ υ) ≤ (a.matrix*P).trace.re ∧
      T.map P ≤ (K⁻¹ * Real.exp ω) • (1 : Mat d) := by sorry
