-- Prove2me | Definitions.hex_c6.hex_d7.Def_CapacityGap_SMUniformRowsSampling
-- name    : CapacityGap_SMUniformRowsSampling
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:25.875296+00:00
-- url     : https://prove2.me/theorems/c6d7ca91-6707-55f6-9e96-509e428e49f0
-- title:
--   Independent uniform queries on a finite support
-- statement:
--   Independent uniform queries on a finite support. A prefix contributes one
--   term for each answer cell, weighted by the number of surviving words.
--
--   Sum over answers and average over a fresh uniform row. Iterating this operator samples the rows independently, including repetitions.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMUniformRowsSampling.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Independent uniform queries on a finite support. A prefix contributes one
term for each answer cell, weighted by the number of surviving words. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- Sum over answers and average over a fresh uniform row. Iterating this
operator samples the rows independently, including repetitions. -/
def freshRow (f : Fin q → X → Y) : Module.End ℝ (Finset X → ℝ) where
  toFun g s := (∑ i, ∑ y, g (cell s (f i) y)) / q
  map_add' u v := by ext s; simp [Finset.sum_add_distrib, add_div]
  map_smul' c u := by ext s; simp [← Finset.mul_sum]; ring













end Nonadditivity.SMUniformRows


