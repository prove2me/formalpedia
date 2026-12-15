-- Prove2me | Theorems.hex_e3.hex_98.Thm_Erdos128_Slab_pos2_single
-- name    : Erdos128.Slab.pos2_single
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:17.565428+00:00
-- url     : https://prove2.me/theorems/e398d049-6841-513b-8db6-f1bfe49f732c
-- title:
--   A single (one cycle-neighbour) never lands in a partial class i+3, i+4
-- statement:
--   A single (one cycle-neighbour) never lands in a partial class `i+3`, `i+4`: it is in a full class or parked in the unused class `i+1`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L332-L335

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.pos2_single : ∀ S : Finset (Fin 5), S.card = 1 → ∀ i s,
    pos2 S i s = i ∨ pos2 S i s = i + 2 ∨ pos2 S i s = i + 1 := by sorry
