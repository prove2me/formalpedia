-- Prove2me | Theorems.hex_f7.hex_7d.Thm_Erdos128_Slab_exists_half_fold
-- name    : Erdos128.Slab.exists_half_fold
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:10.231648+00:00
-- url     : https://prove2.me/theorems/f77dde75-4c73-52b0-b55c-4a8768fd81ab
-- title:
--   Fold lemma
-- statement:
--   **Fold lemma.** For any map `f : V → Fin 5` and any position `i₀`, some half has edge weight at most `max 0 (1/50 - 3/20·(m i₀ + m (i₀+2) - 2/5))` plus the weight of the edges that `f` does not send to edges of `C₅`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L166-L176

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_half_fold {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (i₀ : Fin 5) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 20 * (mass f x i₀ + mass f x (i₀ + 2) - 2 / 5)) +
        badIn G f univ x := by sorry
