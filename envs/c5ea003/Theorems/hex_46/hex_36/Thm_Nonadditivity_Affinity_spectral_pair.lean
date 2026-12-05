-- Prove2me | Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair
-- name    : Nonadditivity.Affinity.spectral_pair
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:23:32.160997+00:00
-- url     : https://prove2.me/theorems/4636a877-bed2-5218-a1e0-19477df770b4
-- title:
--   Trace of a product in spectral coordinates
-- statement:
--   For real weights in two orthonormal bases, the real trace of the product of the corresponding spectral matrices is the sum of all products of the two weights times their squared basis overlaps.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Affinity.lean#L66

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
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

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.Affinity.spectral_pair (U V : unitary (Mat d)) (f g : d → ℝ) :
    (spectral U f * spectral V g).trace.re = ∑ i, ∑ j, f i * g j * mix U V i j := by sorry
