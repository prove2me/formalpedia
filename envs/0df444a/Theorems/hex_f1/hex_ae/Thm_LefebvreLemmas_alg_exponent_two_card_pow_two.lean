-- Prove2me | Theorems.hex_f1.hex_ae.Thm_LefebvreLemmas_alg_exponent_two_card_pow_two
-- name    : LefebvreLemmas.alg_exponent_two_card_pow_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.754345+00:00
-- url     : https://prove2.me/theorems/f1ae0fa3-4d3b-5cd4-97ca-00522883f6fc
-- title:
--   Exponent two card pow two
-- statement:
--   Let $G$ be a finite group in which $x^2 = 1$ for every $x$. Then $|G|$ is a power of $2$.
--   (By Cauchy's theorem, an odd prime divisor $p$ of $|G|$ would give an element of order $p$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise; a finite group of exponent 2 is elementary abelian of order 2^n).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_exponent_two_card_pow_two {G : Type*} [Group G] [Fintype G] (h : ∀ x : G, x ^ 2 = 1) :
    ∃ n : ℕ, Fintype.card G = 2 ^ n := by sorry
end LefebvreLemmas
