-- Prove2me | Theorems.hex_fd.hex_bf.Thm_LefebvreLemmas_alg_index_two_contains_commutator
-- name    : LefebvreLemmas.alg_index_two_contains_commutator
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.90163+00:00
-- url     : https://prove2.me/theorems/fdbf987c-52e5-5ce8-8243-4f4973edc306
-- title:
--   Index two contains commutator
-- statement:
--   Every subgroup $H$ of index $2$ in a group $G$ contains the commutator subgroup: $[G,G] \le H$.
--   (Membership in $H$ behaves like a homomorphism to $\mathbb{Z}/2$: $ab \in H \iff (a \in H \iff b \in H)$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise: G/H has order 2, hence is abelian).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_index_two_contains_commutator {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) : commutator G ≤ H := by sorry
end LefebvreLemmas
