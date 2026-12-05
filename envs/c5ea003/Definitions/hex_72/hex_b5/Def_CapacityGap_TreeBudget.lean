-- Prove2me | Definitions.hex_72.hex_b5.Def_CapacityGap_TreeBudget
-- name    : CapacityGap_TreeBudget
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:50.35727+00:00
-- url     : https://prove2.me/theorems/72b5cfdd-3c34-5e10-ad27-5947dc8037c4
-- title:
--   Deterministic induction for the adaptive linear questions of Lemma 11
-- statement:
--   Deterministic induction for the adaptive linear questions of Lemma 11.
--   At a parity node choose a high-entropy row of minimum posterior error. The
--   affine dimension drops on every fiber, so the error allowance can be charged
--   to original words without controlling posteriors separately on each path.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/TreeBudget.lean

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Deterministic induction for the adaptive linear questions of Lemma 11.
At a parity node choose a high-entropy row of minimum posterior error. The
affine dimension drops on every fiber, so the error allowance can be charged
to original words without controlling posteriors separately on each path. -/
noncomputable section
namespace Nonadditivity.TreeBudget
open Finset

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq V]







def mass (w : V → ℝ) (s : Finset V) := ∑ x ∈ s, w x





end Nonadditivity.TreeBudget


