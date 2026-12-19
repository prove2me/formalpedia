-- Prove2me | Theorems.hex_fd.hex_ef.Thm_MixedPB_value_based_share_can_equal_null_at_zero_share
-- name    : MixedPB.value_based_share_can_equal_null_at_zero_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:01:13.071759+00:00
-- url     : https://prove2.me/theorems/fdefdcf7-32c0-5e83-aac8-d2c68db6e04f
-- title:
--   At $\alpha=0$: $\alpha_{Value\text{-}Based}=\alpha_{Null}$ is possible with $P_0\neq\emptyset$
-- statement:
--   **At available share $\alpha=0$, the gap $\alpha_{\text{Null}}<\alpha_{\text{Value-Based}}$ can vanish.**
--
--   There is a participatory-budgeting instance with a nonempty pre-selected set $P_0$ and available budget share $\alpha=0$, so $B_{\mathrm{MES}}=c(P_0)$, in which the Value-Based method has minimum voter budget share
--
--   $$
--   \alpha_{\text{Value-Based}}=0=\alpha=\alpha_{\text{Null}} .
--   $$
--
--   Take two voters and a single project $p$ of cost $1$, approved only by voter $1$, with $B=1$ and $P_0=\{p\}$. There is no project outside $P_0$, so $v^*=0$. Voter $1$ pays $1$ and voter $2$ pays $0$. At $\alpha=0$ the rebalanced budgets are $b=(0,0)$, so voter $2$'s endowment, and hence the minimum endowment, is $0$.
--
--   This shows that the remark after Proposition 3, "$\alpha_{\text{Null}}<\alpha_{\text{Value-Based}}$ whenever $P_0\neq\emptyset$", needs $\alpha>0$; under that hypothesis it holds by `available_share_lt_value_based_share`.
--
--   **Formalization Note** The threshold value is taken with respect to $B_{\mathrm{MES}}=c(P_0)+0\cdot B$, and satisfaction is cost satisfaction, $\mu=c$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 5, remark after Proposition 3, PDF p. 10 ("alpha_Null < alpha_Value-Based whenever P0 != emptyset"): boundary case alpha = 0.

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem value_based_share_can_equal_null_at_zero_share :
    ∃ (I : Instance 2 (Fin 1)) (P₀ : Finset (Fin 1)) (vstar : ℝ) (b : Fin 2 → ℝ),
      P₀.Nonempty ∧ IsThresholdValue I I.cost (costSet I P₀ + 0 * I.budget) P₀ vstar ∧
      IsRebalanced I 0 (valueBasedPayment I I.cost P₀ vstar) b ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost P₀ vstar) b 0 := by sorry

end MixedPB
