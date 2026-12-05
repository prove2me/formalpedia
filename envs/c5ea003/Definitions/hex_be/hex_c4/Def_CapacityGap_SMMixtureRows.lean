-- Prove2me | Definitions.hex_be.hex_c4.Def_CapacityGap_SMMixtureRows
-- name    : CapacityGap_SMMixtureRows
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:45.547544+00:00
-- url     : https://prove2.me/theorems/bec495dd-bf31-5844-96a6-e089c5579d21
-- title:
--   The mixture-of-uniforms argument in SM Lemma S21
-- statement:
--   The mixture-of-uniforms argument in SM Lemma S21. The mixture is on
--   prefixes of the words ordered by probability. Its mean log size differs
--   from the entropy by at most the logarithm of a harmonic sum.
--
--   Uniform laws on finite sets are nonnegative, including off the support.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMMixtureRows.lean

import Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The mixture-of-uniforms argument in SM Lemma S21. The mixture is on
prefixes of the words ordered by probability. Its mean log size differs
from the entropy by at most the logarithm of a harmonic sum. -/

noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators





variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]



omit [Fintype X] [Nonempty X] in
/-- Uniform laws on finite sets are nonnegative, including off the support. -/
theorem uniformOn_nonneg (S : Finset X) (x : X) : 0 ≤ Bell.uniformOn S x := by
  unfold Bell.uniformOn
  split <;> positivity





end Nonadditivity.SMRows


