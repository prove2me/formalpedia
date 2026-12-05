-- Prove2me | Theorems.hex_88.hex_62.Thm_Nonadditivity_SMUniformRows_independent_rows_difference
-- name    : Nonadditivity.SMUniformRows.independent_rows_difference
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:45.703851+00:00
-- url     : https://prove2.me/theorems/8862447f-7359-5afe-8e4a-a9b59b555cfc
-- title:
--   At depth j there are at most |Y|^j possible answer cells for fixed
-- statement:
--   At depth j there are at most |Y|^j possible answer cells for fixed
--   drawn rows. A constant loss per small cell therefore costs at most that
--   many copies of the loss.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMUniformRowsSampling.lean#L58-L88

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_c6.hex_d7.Def_CapacityGap_SMUniformRowsSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Independent uniform queries on a finite support. A prefix contributes one
term for each answer cell, weighted by the number of surviving words. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

theorem Nonadditivity.SMUniformRows.independent_rows_difference (f : Fin q → X → Y) (hq : 0<q)
    (information : Finset X → ℝ)
    (cost : X → ℝ) (gain penalty : ℝ)
    (one : ∀ s, (∑ x ∈ s, (gain-cost x)) - penalty ≤
      information s - freshRow f information s)
    (s : Finset X) (ℓ : ℕ) (rate : ℝ)
    (small : ∀ j < ℓ, (Fintype.card Y : ℝ)^j * penalty ≤ (gain-rate)*s.card) :
    (ℓ : ℝ) * ((s.card : ℝ)*rate - ∑ x ∈ s, cost x) ≤ information s - (freshRow f ^ ℓ) information s := by sorry
