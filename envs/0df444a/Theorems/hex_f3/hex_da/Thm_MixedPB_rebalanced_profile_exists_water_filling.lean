-- Prove2me | Theorems.hex_f3.hex_da.Thm_MixedPB_rebalanced_profile_exists_water_filling
-- name    : MixedPB.rebalanced_profile_exists_water_filling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:17.136652+00:00
-- url     : https://prove2.me/theorems/f3da9393-0f0d-50d9-9da3-89c56a26b4a7
-- title:
--   Rebalanced budget profiles exist (water filling)
-- statement:
--   Every instance admits a rebalanced budget profile, and one is given by water filling (Definition 7 and its footnote).
--
--   Let $I$ be a participatory-budgeting instance with total budget $B>0$ and $n\ge 1$ voters. Let $\alpha\ge 0$, and let $(\pi_i)_{i\in N}$ be arbitrary real voter payments. Then there exist a water level $L\in\mathbb R$ and voter budgets
--   $$
--   b_i=\max\{0,\;L-\pi_i\}\qquad(i\in N)
--   $$
--   such that:
--
--   1. $(b_i)_{i\in N}$ is a rebalanced budget profile: $b_i\ge 0$, $\sum_i b_i=\alpha B$, and $b$ maximizes the minimum total endowment $\min_i(\pi_i+b_i)$ among all such profiles;
--   2. the minimum total endowment of $b$ is exactly $L$.
--
--   So the rebalancing step of a pre-allocation method is always well defined, which the paper assumes implicitly when it describes the process as pouring $\alpha B$ units of water into the bucket whose floor is the bar chart of the payments.
--
--   **Formalization Note** The statement uses the predicates `IsRebalanced` and `IsMinimumEndowment` from `Def_MixedPB_Preallocation`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing process, well-definedness) and its water-filling footnote; arXiv 2606.23320v2

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalanced_profile_exists_water_filling {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π : Fin n → ℝ) :
    ∃ L : ℝ, ∃ b : Fin n → ℝ, (∀ i, b i = max 0 (L - π i)) ∧
      IsRebalanced I α π b ∧ IsMinimumEndowment π b L := by sorry

end MixedPB
