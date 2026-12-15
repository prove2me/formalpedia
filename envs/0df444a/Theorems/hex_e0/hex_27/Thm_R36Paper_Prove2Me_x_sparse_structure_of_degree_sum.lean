-- Prove2me | Theorems.hex_e0.hex_27.Thm_R36Paper_Prove2Me_x_sparse_structure_of_degree_sum
-- name    : R36Paper.Prove2Me.x_sparse_structure_of_degree_sum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:55.639571+00:00
-- url     : https://prove2.me/theorems/e027d339-9686-56dc-bcd2-5c1f54a0ee6d
-- title:
--   X3 — Sparse structure of the seven-point remainder
-- statement:
--   Suppose Good G and L has seven vertices, each independent subset has at most three vertices, and the sum of red degrees internal to L is at most twelve. Then there exist an isolated red edge and a two-regular five-point block in L, with exactly the properties packaged in XSparse. This is the degree-one analytic variant of the five-cycle argument in X3.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.3, X3; equivalent degree-one formalization, PDF p. 6 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=6).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good
import Definitions.hex_e1.hex_d4.Def_R36Paper_Prove2Me_blockLabel
import Definitions.hex_f6.hex_81.Def_R36Paper_Prove2Me_XSparse

open SimpleGraph Finset
open scoped BigOperators

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x_sparse_structure_of_degree_sum (h : Good G) (L : Finset V)
    (hL : L.card = 7)
    (hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3)
    (hsum : (∑ s ∈ L, (blockLabel G L s).card) ≤ 12) :
    Nonempty (XSparse G L) := by
  sorry

end R36Paper.Prove2Me
