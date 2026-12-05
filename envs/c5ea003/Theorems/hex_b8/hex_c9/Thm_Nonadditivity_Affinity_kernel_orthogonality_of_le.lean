-- Prove2me | Theorems.hex_b8.hex_c9.Thm_Nonadditivity_Affinity_kernel_orthogonality_of_le
-- name    : Nonadditivity.Affinity.kernel_orthogonality_of_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:29:52.349172+00:00
-- url     : https://prove2.me/theorems/b8c975f1-c833-5c1e-8821-389adb443615
-- title:
--   Domination implies orthogonality to the reference kernel
-- statement:
--   If a finite positive state is bounded above by a scalar multiple of a reference state, a positive-eigenvalue vector of the first state has zero squared overlap with every zero-eigenvalue vector of the reference state.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Affinity.lean#L277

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

theorem Nonadditivity.Affinity.kernel_orthogonality_of_le (a b : DensityMatrix d) {K : ℝ}
    (hdom : a.matrix ≤ K • b.matrix) (i j : d)
    (ha : 0 < a.weights i) (hb : b.weights j = 0) : mix (basis a) (basis b) i j = 0 := by sorry
