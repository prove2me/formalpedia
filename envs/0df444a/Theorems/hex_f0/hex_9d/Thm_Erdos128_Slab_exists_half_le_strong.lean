-- Prove2me | Theorems.hex_f0.hex_9d.Thm_Erdos128_Slab_exists_half_le_strong
-- name    : Erdos128.Slab.exists_half_le_strong
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:23.669059+00:00
-- url     : https://prove2.me/theorems/f09dea2e-e320-50c9-ac49-8fd7281fa576
-- title:
--   Strengthened slab lemma
-- statement:
--   **Strengthened slab lemma.** Let `G` be triangle-free with an induced 5-cycle `c`, choose a lean `σ v` for every vertex, and assume the ten halves built from the folds `lfold G c σ i` are feasible. Then some half has edge weight at most `1/50 - 3ε*/100 - ε*²/50 + Bbar`, where `ε* = x(singles) + 3·x(free)` and `Bbar` is the average weight of bad edges inside the ten halves.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L401-L414

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.exists_half_le_strong (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hF : Feasible (lfold G c σ) x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * epsStar G c x - epsStar G c x ^ 2 / 50 +
        Bbar G (lfold G c σ) x := by sorry
