-- Prove2me | Definitions.hex_39.hex_4f.Def_CapacityGap_SMRowTranscript
-- name    : CapacityGap_SMRowTranscript
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:07.664324+00:00
-- url     : https://prove2.me/theorems/394fb69e-a4b2-572a-8e5b-8101dd6aba5e
-- title:
--   SMRow Transcript (CapacityGap)
-- statement:
--   The answer tuple to one specified (possibly repeating) list of rows. Words consistent with all answers to the specified tuple of rows.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMRowTranscript.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_c6.hex_d7.Def_CapacityGap_SMUniformRowsSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- The answer tuple to one specified (possibly repeating) list of rows. -/
def answers (f : Fin q → X → Y) {ℓ : ℕ} (r : Fin ℓ → Fin q) (x : X) : Fin ℓ → Y :=
  fun j => f (r j) x

/-- Words consistent with all answers to the specified tuple of rows. -/
def transcriptFiber (f : Fin q → X → Y) {ℓ : ℕ} (s : Finset X)
    (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) : Finset X :=
  s.filter fun x => ∀ j, f (r j) x = a j





end Nonadditivity.SMUniformRows


