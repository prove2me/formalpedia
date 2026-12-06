-- Prove2me | Theorems.hex_fd.hex_c1.Thm_Kyprianou_Ch09_McKean_strictPassageRunningInfimumGeometry
-- name    : Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:56.218739+00:00
-- url     : https://prove2.me/theorems/fdc1e8eb-8f2b-5874-9b54-edb5c4ec5f0d
-- title:
--   Strict lower passage, finite contact and the running infimum at a later horizon
-- statement:
--   For a right-continuous real path with bounded-below values through a positive, possibly infinite horizon, strict passage before the horizon implies the running infimum is strictly below the level; the latter event implies finite passage no later than the horizon. The finite stopped value is at or below the level and all earlier observations are at or above it.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Strict lower passage is observed strictly below the level by a later
horizon, and a strict observation by the horizon forces finite passage
no later than the horizon. The finite passage value lies below or at the
boundary; prior values lie at or above it unless passage is immediate. -/

theorem Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry (f : ℝ≥0 → ℝ) (a : ℝ) (T : WithTop ℝ≥0)
    (hT : 0 < T) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hBdd : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let A := {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ f s < a ∧ t = (s : WithTop ℝ≥0)}
    let τ := sInf A
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})
    (τ < T → I < a) ∧
    (I < a → τ ≠ ⊤ ∧ τ ≤ T) ∧
    (∀ u : ℝ≥0, τ = (u : WithTop ℝ≥0) → f u ≤ a) ∧
    (∀ u : ℝ≥0, (u : WithTop ℝ≥0) < τ → a ≤ f u) := by sorry
