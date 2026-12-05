-- Prove2me | Theorems.hex_1d.hex_34.Thm_Nonadditivity_SMRows_prefix_mixture
-- name    : Nonadditivity.SMRows.prefix_mixture
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:23.257142+00:00
-- url     : https://prove2.me/theorems/1d3437fe-4cfa-555d-a37d-456eab6b0d74
-- title:
--   Decompose a finite law into uniform laws on nonempty sets, with explicit
-- statement:
--   Decompose a finite law into uniform laws on nonempty sets, with explicit
--   harmonic overhead in the weighted logarithms of their cardinalities.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMMixtureRows.lean#L44-L134

import Definitions.hex_be.hex_c4.Def_CapacityGap_SMMixtureRows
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


open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators





variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem Nonadditivity.SMRows.prefix_mixture (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    ∃ (S : Fin (Fintype.card X) → Finset X) (t : Fin (Fintype.card X) → ℝ),
      (∀ j, (S j).Nonempty) ∧ (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧
      (∀ x, w x = ∑ j, t j * Bell.uniformOn (S j) x) ∧
      shannon w ≤ (∑ j, t j * Real.log (S j).card) +
        Real.log (1 + Real.log (Fintype.card X)) := by sorry
