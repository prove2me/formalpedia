-- Prove2me | Theorems.hex_fb.hex_c7.Thm_MixedPB_mes_style_arbitrarily_weak_violation_after_any_greedy
-- name    : MixedPB.mes_style_arbitrarily_weak_violation_after_any_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:58:16.745345+00:00
-- url     : https://prove2.me/theorems/fbc79d80-5527-509c-901f-18619e5c021f
-- title:
--   MES-Style after any Greedy variant violates arbitrarily weak EJR and EJR+ up to $k$ projects
-- statement:
--   **MES-Style pre-allocation can violate arbitrarily weak EJR and EJR+ up to $k$ projects, after either variant of Greedy.**
--
--   Fix any $k\in\mathbb N$, any $\theta>0$, and either variant of Greedy (standard, or with early stopping). Then there is an instance with the following properties.
--
--   1. Greedy, run from $\emptyset$ with budget $B_G\ge0$, selects $P_0$.
--   2. The remaining budget is $\alpha B=B-c(P_0)$.
--   3. The voters' payments $\pi$ for $P_0$ come from the MES-Style method, started with budgets $B/n$ and run in some processing order of $P_0$ (Method 2).
--   4. $b$ is the rebalanced pre-allocation profile (Definition 7), and $\alpha_{M}$ is the resulting minimum voter budget share (Definition 9).
--   5. $P^*$ is an outcome of MES with cost satisfaction, run from $P_0$ with budgets $b$.
--
--   In this instance the outcome $P^*$ violates both of the following:
--
--   - $\theta\alpha_M$-budget EJR up to $k$ projects (Definition 15);
--   - $\theta\alpha_M$-budget EJR+ up to $k$ projects (Definition 8).
--
--   Proposition 7 of the source shows that MES-Style can violate $\alpha$-budget EJR up to $k$ projects after Greedy with tie-breaking in favor of large projects. This result strengthens it in three ways:
--
--   - it holds for both Greedy variants and any tie-breaking, in particular for the early-stopping variant, which repairs Equal-Split (Theorem 3);
--   - the violated share is the minimum voter budget share $\alpha_M$ of MES-Style rather than the available share $\alpha$;
--   - the factor $\theta$ is arbitrary.
--
--   So, unlike Equal-Split, MES-Style is not rescued by early stopping.
--
--   **Formalization Note** The statement is the negation of the universal claim over all instances, Greedy outcomes, MES-Style payments (any processing order), rebalanced profiles, minimum shares, and MES outcomes. It asserts that the outcome satisfies `EJRk I (θ * αM) k Pstar ∨ EJRPlusK I (θ * αM) k Pstar`, and is stated with `B_MES = I.budget`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 7 (MES-Style violates alpha-budget EJR up to k projects after Greedy), Method 2 (MES-Style), Definitions 7-9, 15; Section 3.2 (Greedy with early stopping). Strengthening: both Greedy variants, share alpha_M, arbitrary factor.

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_style_arbitrarily_weak_violation_after_any_greedy (k : ℕ) (θ : ℝ) (hθ : 0 < θ) (v : GreedyVariant) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αM : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hbudget : I.budget = costSet I pre + α * I.budget)
      (hstyle : IsMESStylePayment I I.budget pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αM)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRk I (θ * αM) k Pstar ∨ EJRPlusK I (θ * αM) k Pstar) := by sorry

end MixedPB
