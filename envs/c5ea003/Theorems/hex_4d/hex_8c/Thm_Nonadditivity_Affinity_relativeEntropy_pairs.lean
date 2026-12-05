-- Prove2me | Theorems.hex_4d.hex_8c.Thm_Nonadditivity_Affinity_relativeEntropy_pairs
-- name    : Nonadditivity.Affinity.relativeEntropy_pairs
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:25:33.344228+00:00
-- url     : https://prove2.me/theorems/4d8cf988-33eb-5ecd-83d7-5699ac6578fe
-- title:
--   Eigenvalue-pair expression for relative entropy
-- statement:
--   The finite logarithmic trace expression for two states equals the average difference of their log eigenvalues. Each pair has weight equal to the first eigenvalue times the squared overlap of the two eigenvectors. The matrix logarithm uses Lean’s real logarithm at zero; the affinity application separately assumes support inclusion.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Affinity.lean#L99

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

theorem Nonadditivity.Affinity.relativeEntropy_pairs (a b : DensityMatrix d) :
    relativeEntropy a b = ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
      (Real.log (a.weights i) - Real.log (b.weights j)) := by sorry
