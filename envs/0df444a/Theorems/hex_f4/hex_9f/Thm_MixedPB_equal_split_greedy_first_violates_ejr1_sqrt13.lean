-- Prove2me | Theorems.hex_f4.hex_9f.Thm_MixedPB_equal_split_greedy_first_violates_ejr1_sqrt13
-- name    : MixedPB.equal_split_greedy_first_violates_ejr1_sqrt13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:51.545286+00:00
-- url     : https://prove2.me/theorems/f49fe8f7-c2cf-5e4c-a5c0-c258de943a13
-- title:
--   Greedy then Equal-Split MES violates $\theta\alpha$-budget EJR1 for $\theta > \frac{5-\sqrt{13}}{2}$
-- statement:
--   **Greedy followed by Equal-Split MES can violate $\theta\alpha$-budget EJR up to one project, for every $\theta>\frac{5-\sqrt{13}}2\approx0.6972$.**
--
--   Let $\theta>\frac{5-\sqrt{13}}2$. There is a participatory budgeting instance $I$ with budget $B$, a Greedy budget $B_{\mathrm G}>0$, an MES budget $B_{\mathrm{MES}}\ge B_{\mathrm G}$ and an available budget share $\alpha$, with the following properties.
--
--   1. $P_0$ is an outcome of Greedy with budget $B_{\mathrm G}$, started from the empty set, with ties broken in favor of large projects.
--   2. The rule input is admissible: $0<B_{\mathrm{MES}}\le B$ and $c(P_0)\le B_{\mathrm{MES}}$. Moreover, $B_{\mathrm{MES}}=c(P_0)+\alpha B$.
--   3. $\pi$ is the Equal-Split pre-allocation of $P_0$, and $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7).
--   4. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$, with ties broken in favor of large projects.
--   5. $P^*$ does **not** satisfy $\theta\alpha$-budget EJR up to one project (Definition 15 with $k=1$).
--
--   Theorem 4 of the source states the case $\theta=1$ (its "$k=1$" Greedy-first clause for Equal-Split). This statement shows that the violation persists down to the factor $\frac{5-\sqrt{13}}2$. By `MixedPB.equal_split_greedy_half_ejr_k`, the factor $\tfrac12$ is always safe.
--
--   **Formalization Note** The instance is the family of `MixedPB.equal_split_greedy_ejr1_factor_upper_bound_sqrt13`, with extra voters who approve nothing. Their number is chosen so that $\alpha B/n$ is close enough to the common endowment $1$. Both Greedy and MES pick the most expensive among the tied projects.
--
--
--   **Note.** This is weaker than `MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds_available_share` (factor $\tfrac23$), which was already on the platform.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 4 (thm:violations, k=1 Greedy-first clause), Definitions 1, 7, 15; Method 3

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_first_violates_ejr1_sqrt13 (θ : ℝ)
    (hθ : (5 - Real.sqrt 13) / 2 < θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I (θ * α) 1 Pstar := by sorry

end MixedPB
