-- Prove2me | Theorems.hex_e5.hex_45.Thm_R36Paper_Prove2Me_block_singleton_capacity
-- name    : R36Paper.Prove2Me.block_singleton_capacity
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:29.217581+00:00
-- url     : https://prove2.me/theorems/e54510da-d9a2-546c-956e-3f36fcd31402
-- title:
--   X2 — One block has at most four singleton targets
-- statement:
--   Suppose Good G, B an independent four-set, L disjoint from B, and z outside both sets. Suppose z is non-adjacent to every member of B and each member of L is non-adjacent to z. At most four vertices s in L have exactly one red neighbour in B. This is the single-block capacity estimate, an instance of the unique-neighbour injectivity principle related to Cariolaro's Claim 2.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.2, X2; §6, comparison with Cariolaro, PDF p. 5 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=5).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good
import Definitions.hex_e1.hex_d4.Def_R36Paper_Prove2Me_blockLabel

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem block_singleton_capacity (h : Good G) (B L : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hLB : Disjoint L B) (z : V) (hzB : z ∉ B) (hzL : z ∉ L)
    (hzBblack : ∀ b ∈ B, ¬ G.Adj z b)
    (hzLblack : ∀ s ∈ L, ¬ G.Adj s z) :
    (L.filter (fun s => (blockLabel G B s).card = 1)).card ≤ 4 := by
  sorry

end R36Paper.Prove2Me
