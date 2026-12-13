-- Prove2me | Theorems.hex_ef.hex_1c.Thm_JezernikReineke2026_lemma_3_10
-- name    : JezernikReineke2026.lemma_3_10
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:45.194769+00:00
-- url     : https://prove2.me/theorems/ef1c09d7-6c93-53d6-8cfd-c4e4b2bc2b0b
-- title:
--   Lemma 3.10: expected number of overlapping pairs
-- statement:
--   There is a constant K (depending only on q) such that for all j, u, w the expected number of pairs of subrepresentations of dimension vector (d, d + r) with W != W', dim(U cap U') = u and dim(W cap W') = 2r + w is at most K q^(-u^2 + w(3u - w - 2r)). (The independence statement for w = 0 is not formalized.)
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, Lemma 3.10

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem lemma_3_10 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ K : ℝ, ∀ j u w : ℕ,
      mean F 2 (2 * Nat.fib (2 * j))
          (fun T => (numPairs F T (Nat.fib (2 * j)) (Nat.fib (2 * j - 2)) u w : ℝ)) ≤
        K * (Fintype.card F : ℝ) ^ (-(u : ℝ) ^ 2 +
          (w : ℝ) * (3 * u - w - 2 * (Nat.fib (2 * j - 2) : ℝ))) := by
  sorry

end JezernikReineke2026
