-- Prove2me | Theorems.hex_fc.hex_42.Thm_MixedPB_ex_post_min_share_shift
-- name    : MixedPB.ex_post_min_share_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:44:13.185702+00:00
-- url     : https://prove2.me/theorems/fc42e58f-79f7-5194-9110-ff033d77b748
-- title:
--   Ex-post budget increase shifts the minimum share by xβ/B
-- statement:
--   The ex-post budget-increase variant shifts the minimum voter budget share by exactly $x\beta/B$.
--
--   Let $I$ be a participatory-budgeting instance with budget $B>0$ and $n$ voters. Let $P_0$, $\alpha$ and the step $\beta$ be given, and let $x\in\mathbb N$. In the ex-post variant of Appendix D, a pre-allocation profile $(\pi,b)$ at share $\alpha$ is computed first, and then every voter receives an extra $x\beta/n$:
--   $$
--   b^x_i=b_i+\frac{x\beta}{n}.
--   $$
--   If $s$ is the minimum voter budget share of $(\pi,b)$ (Definition 9), then the minimum voter budget share of $(\pi,b^x)$ is
--   $$
--   s+\frac{x\beta}{B}.
--   $$
--
--   So the ex-post variant raises the share parameter exactly as much as the MES share itself ($\alpha^x=\alpha+x\beta/B$). Together with [ex-post ≤ intermediate](p2m:theorem/359f520c-70a1-5ffe-a5da-939debb9d861), this pins the ex-post guarantee between $s+x\beta/B$ and the intermediate one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (ex-post budget-increase variant b_i^x = b_i + x beta / n), Definition 9; arXiv 2606.23320v2

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem ex_post_min_share_shift {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b bx : Fin n → ℝ) (s : ℝ)
    (hpost : IsExPostIncrease I P₀ α β x π b bx)
    (hs : IsMinimumVoterBudgetShare I π b s) :
    IsMinimumVoterBudgetShare I π bx (s + (x : ℝ) * β / I.budget) := by sorry

end MixedPB
