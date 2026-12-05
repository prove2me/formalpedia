-- Prove2me | Definitions.hex_cb.hex_e1.Def_CapacityGap_SMUniformRowsQuantum
-- name    : CapacityGap_SMUniformRowsQuantum
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:23.828294+00:00
-- url     : https://prove2.me/theorems/cbe1a8a6-9a6d-5abe-abf4-9e3e6bcf78ba
-- title:
--   Holevo information of the uniform posterior on a prefix fiber
-- statement:
--   Holevo information of the uniform posterior on a prefix fiber.
--
--   The Holevo information times the number of words in a prefix fiber.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMUniformRowsQuantum.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
import Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Holevo information of the uniform posterior on a prefix fiber. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fintype X] in
theorem uniform_nonneg (s : Finset X) (x : X) : 0 ≤ Bell.uniformOn s x := by
  unfold Bell.uniformOn
  split <;> positivity





/-- The Holevo information times the number of words in a prefix fiber. -/
def fiberInformation (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).vonNeumann -
    ∑ x ∈ s, (ρ x).vonNeumann







end Nonadditivity.SMUniformRows


