-- Prove2me | Theorems.hex_eb.hex_67.Thm_OnlineListLabeling_lemma7_subproblemFits
-- name    : OnlineListLabeling.lemma7_subproblemFits
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:36:18.599211+00:00
-- url     : https://prove2.me/theorems/eb67fdfe-5739-5e95-9a4c-e0eacd36350a
-- title:
--   Lemma 7 — subproblem capacity
-- statement:
--   Under the dense slack condition, every depth-$i$ subproblem of the static Zeno embedding contains at most $\lfloor m/2^i\rfloor$ elements, even when that subproblem receives the larger rounded slot count. This statement supplies the capacity invariant.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 10, Lemma 7. https://arxiv.org/pdf/2203.02763v3#page=11

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem lemma7_subproblemFits :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m →
          ∀ i : ℕ, ∀ s ∈ (zenoTree m n ε p).levelNodes i, s.count ≤ m / 2 ^ i := by sorry

end OnlineListLabeling
