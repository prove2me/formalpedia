-- Prove2me | Theorems.hex_ce.hex_8a.Thm_Nonadditivity_Affinity_binned_core_packing
-- name    : Nonadditivity.Affinity.binned_core_packing
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:00:55.377578+00:00
-- url     : https://prove2.me/theorems/ce8a27d6-c041-5222-b884-1002715bad02
-- title:
--   When every Kraus operator commutes with the output, its core fixes the
-- statement:
--   When every Kraus operator commutes with the output, its core fixes the
--   output spectral windows bimodularly. The matched-bin test obeys the packing
--   bound calculated from the two bins' eigenvalue endpoints.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WindowTests.lean#L227-L290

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

theorem Nonadditivity.Affinity.binned_core_packing {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (scale : L → ℝ) (cap : ℝ)
    (hs : ∀ l, 0 ≤ scale l) (hcap : 0 ≤ cap)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → 1 ≤ scale l * a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → scale l * (T.output a).weights j ≤ cap) :
    T.map (binnedEffect a (T.output a) τ υ) ≤ cap • (1 : Mat d) := by sorry
