-- Prove2me | Theorems.hex_fd.hex_cf.Thm_JezernikReineke2026_lemma_3_8
-- name    : JezernikReineke2026.lemma_3_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:12.572638+00:00
-- url     : https://prove2.me/theorems/fdcf2a8a-ce84-5831-94b5-850cd51d616f
-- title:
--   Lemma 3.8: 0 <= X_d - X <= C_q q^d X_{d+1}
-- statement:
--   With X the number of witnesses and X_c the number of subrepresentations of dimension vector (c, d + r): X <= X_d and X_d - X <= C_q q^d X_{d+1}.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, Lemma 3.8

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem lemma_3_8 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (T : Fin 2 → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    (numWitnesses F T d r : ℝ) ≤ numSubreps F T d (d + r) ∧
      (numSubreps F T d (d + r) : ℝ) - numWitnesses F T d r ≤
        Cq (Fintype.card F) * (Fintype.card F : ℝ) ^ d * numSubreps F T (d + 1) (d + r) := by
  sorry

end JezernikReineke2026
