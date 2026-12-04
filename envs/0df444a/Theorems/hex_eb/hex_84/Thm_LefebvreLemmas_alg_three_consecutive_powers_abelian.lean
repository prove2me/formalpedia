-- Prove2me | Theorems.hex_eb.hex_84.Thm_LefebvreLemmas_alg_three_consecutive_powers_abelian
-- name    : LefebvreLemmas.alg_three_consecutive_powers_abelian
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:50.778123+00:00
-- url     : https://prove2.me/theorems/eb84eb40-e2cb-5875-a8a2-3a69ea225ae3
-- title:
--   Three consecutive powers abelian
-- statement:
--   Let $G$ be a group and $n \in \mathbb{N}$. If $(ab)^i = a^i b^i$ holds for all $a, b \in G$ and
--   for the three consecutive exponents $i = n, n+1, n+2$, then $G$ is abelian.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical textbook exercise; appears among the group-theory exercises of I. N. Herstein, Topics in Algebra).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_three_consecutive_powers_abelian {G : Type*} [Group G] (n : ℕ)
    (h0 : ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n)
    (h1 : ∀ a b : G, (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1))
    (h2 : ∀ a b : G, (a * b) ^ (n + 2) = a ^ (n + 2) * b ^ (n + 2)) (a b : G) :
    a * b = b * a := by sorry
end LefebvreLemmas
