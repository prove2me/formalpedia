-- Prove2me | Theorems.hex_e3.hex_d2.Thm_BlackBoxContracts_claim_4_2
-- name    : BlackBoxContracts.claim_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:34.210991+00:00
-- url     : https://prove2.me/theorems/e3d20f55-5860-5ff1-9e37-fd9c71fe1e3f
-- title:
--   Claim 4.2 (proof of Proposition 4.1) — the reward of Table 2 is monotone and subadditive
-- statement:
--   For every $n\ge1$ the reward $f$ of Table 2 on $\{x,y\}\cup[2n]$ is monotone and subadditive.
--
--   Differences from the source:
--   - encoding: agents {x, y} ∪ [2n], one action each → Agents2 n = Fin 2 ⊕ Fin (2n), x = inl 0, y = inl 1, j ∈ [2n] as inr (j − 1), owner = id; [n] = first n elements of [2n]; reason: relabeling; same instance
-- source:
--   arXiv:2511.19358v1, Claim 4.2 (proof of Proposition 4.1), p. 19

import Mathlib
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Claim 4.2** (proof of Proposition 4.1, arXiv:2511.19358v1, p. 19). The function `f` of
Table 2 is monotone and subadditive, for every `n ≥ 1`. -/
theorem claim_4_2 (n : ℕ) (hn : 1 ≤ n) :
    IsMonotone (table2Reward n) ∧ IsSubadditive (table2Reward n) := by sorry

end BlackBoxContracts
