-- Prove2me | Theorems.hex_ec.hex_89.Thm_MixedPB_greedy_early_stopping_below_standard
-- name    : MixedPB.greedy_early_stopping_below_standard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:27:50.671539+00:00
-- url     : https://prove2.me/theorems/ec891c1e-de50-53cd-b37a-b534db3829f2
-- title:
--   Early-stopping Greedy outcome is contained in a standard Greedy outcome
-- statement:
--   **Greedy with early stopping stops at a prefix of a standard Greedy run**, so it spends weakly less and generates weakly lower utilitarian welfare.
--
--   Let $I$ be a participatory budgeting instance, $B_{\mathrm G}$ a Greedy budget and $P_0$ a set of pre-selected projects. If $T$ is an outcome of Greedy with early stopping, $\mathrm{Greedy}_{\mathrm{ES}}(B_{\mathrm G},P_0)$, then there is an outcome $T'$ of the standard rule $\mathrm{Greedy}(B_{\mathrm G},P_0)$ with
--
--   $$
--   T\subseteq T',\qquad c(T)\le c(T'),\qquad uw(T)\le uw(T').
--   $$
--
--   Every early-stopping step selects the most supported unselected project, which is then also a most supported affordable project, so it is a valid standard Greedy step. After early stopping, standard Greedy can continue from $T$. This makes precise the remark in Section 3.2 that early stopping proceeds "rather than continuing to select increasingly inefficient projects", "despite potentially generating lower utilitarian welfare". Within a mixed rule, the budget $c(T')-c(T)$ that the early-stopping variant leaves unspent is passed on to later rules.
--
--   **Formalization Note** Both variants retain arbitrary tie-breaking. Welfare is utilitarian welfare under cost satisfaction.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 3.2 (PDF p. 6): Greedy with early stopping, 'despite potentially generating lower utilitarian welfare'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem greedy_early_stopping_below_standard {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ T : Finset P)
    (h : IsGreedyOutcome I .earlyStopping B_G P₀ T) :
    ∃ T', IsGreedyOutcome I .standard B_G P₀ T' ∧ T ⊆ T' ∧
      costSet I T ≤ costSet I T' ∧ welfare I T ≤ welfare I T' := by sorry

end MixedPB
