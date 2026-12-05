-- Prove2me | Theorems.hex_e9.hex_f6.Thm_Nonadditivity_SMUniformRows_freshRow_transcripts
-- name    : Nonadditivity.SMUniformRows.freshRow_transcripts
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:45.956907+00:00
-- url     : https://prove2.me/theorems/e9f607ae-d0d1-5f8f-9f8b-e532661ecb32
-- title:
--   An iteration of the fresh-row operator is exactly the uniform product
-- statement:
--   An iteration of the fresh-row operator is exactly the uniform product
--   measure on ordered row samples with replacement. Answer cells are summed
--   inside each fixed row tuple. The observable carries its own cell weight.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMRowTranscript.lean#L23-L47

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_39.hex_4f.Def_CapacityGap_SMRowTranscript
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

theorem Nonadditivity.SMUniformRows.freshRow_transcripts (f : Fin q → X → Y) (ℓ : ℕ) (u : Finset X → ℝ) (s : Finset X) :
    (freshRow f ^ ℓ) u s =
      (∑ r : Fin ℓ → Fin q,∑ a : Fin ℓ → Y,u (transcriptFiber f s r a)) / (q:ℝ)^ℓ := by sorry
