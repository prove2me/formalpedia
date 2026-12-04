-- Prove2me | Theorems.hex_ef.hex_63.Thm_NearlyOptimalListLabeling_corollary2
-- name    : NearlyOptimalListLabeling.corollary2
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:02:38.138367+00:00
-- url     : https://prove2.me/theorems/ef63d852-34f5-561a-9322-959448cd9904
-- title:
--   Corollary 2 — constant fractional excess
-- statement:
--   Fix $0<\varepsilon\le M$. For arrays satisfying $(1+\varepsilon)n\le m\le(1+M)n$, there exists an online policy with amortized expected insertion and deletion cost
--   $$
--   O((\log n)(\log\log n)^3).
--   $$
--
--   The hidden constant is uniform over these array sizes and the fixed input sequence, and may depend on the fixed slack bounds.
--
--   **Formalization note.** The $\Theta(1)$ fractional excess is given by fixed real bounds $0<\varepsilon\le M$. One size threshold and cost constant work for all integer sizes in that range, and may depend on the two fixed bounds.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §3, p. 3. https://arxiv.org/pdf/2405.00807v1#page=4

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
open OnlineListLabeling

namespace NearlyOptimalListLabeling

theorem corollary2 (ε M : ℝ) (hε : 0 < ε) (hM : ε ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
      (1 + ε) * n ≤ (m : ℝ) → (m : ℝ) ≤ (1 + M) * n →
      ∃ A : Policy (Layout m) n, A.amortized relabelCharge (C * seeSawRate n) := by sorry

end NearlyOptimalListLabeling
