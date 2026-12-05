-- Prove2me | Theorems.hex_e7.hex_b9.Thm_Nonadditivity_Affinity_jensen_affinity
-- name    : Nonadditivity.Affinity.jensen_affinity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:27:42.098334+00:00
-- url     : https://prove2.me/theorems/e7b92c12-8db1-57cc-9708-f886346adca5
-- title:
--   Relative entropy bounds the square-root affinity
-- statement:
--   When the support of the first density matrix lies in that of the second, the trace of the product of their positive square roots is at least the exponential of minus one half their relative entropy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Affinity.lean#L120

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

theorem Nonadditivity.Affinity.jensen_affinity (a b : DensityMatrix d)
    (hsupp : ∀ i j, 0 < a.weights i → b.weights j = 0 → mix (basis a) (basis b) i j = 0) :
    Real.exp (-(relativeEntropy a b)/2) ≤ (root a * root b).trace.re := by sorry
