-- Prove2me | Theorems.hex_fc.hex_f0.Thm_MixedPB_preallocation_invariant_under_change_of_currency
-- name    : MixedPB.preallocation_invariant_under_change_of_currency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:49:02.941046+00:00
-- url     : https://prove2.me/theorems/fcf07bfd-767b-58e7-b42d-b6c7e813cacd
-- title:
--   Pre-allocation and the minimum voter budget share are invariant under a change of currency
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters and projects whose costs and budgets differ by a common factor $s>0$: $c'(p)=s\,c(p)$ for every project and $B'=s\,B$ (a change of currency). Fix a pre-selected set $P_0$, a share $\alpha$, a value $\alpha_M$, stage-1 payments $(\pi_i)$ and voter budgets $(b_i)$. Then:
--
--   1. $(s\pi_i)_i$ is a feasible stage-1 payment profile for $P_0$ in $I'$ iff $(\pi_i)_i$ is one in $I$;
--   2. $(s b_i)_i$ is the rebalanced budget profile of $(s\pi_i)_i$ at share $\alpha$ in $I'$ iff $(b_i)_i$ is that of $(\pi_i)_i$ in $I$ (Definition 7, stage 2);
--   3. consequently $((s\pi_i),(s b_i))$ is a pre-allocation profile (Definition 7) in $I'$ iff $((\pi_i),(b_i))$ is one in $I$;
--   4. the minimum voter budget share (Definition 9) is the same: $\alpha_M$ is the minimum voter budget share of $((s\pi_i),(s b_i))$ in $I'$ iff it is that of $((\pi_i),(b_i))$ in $I$.
--
--   So the pre-allocation step of the mixed rules framework commutes with a change of currency, and the minimum voter budget share, a dimensionless quantity, does not depend on the currency. Together with the currency invariance of MES and of EJR+ up to any project, the proportionality guarantees of Theorems 1–5 are statements about the instance only up to the choice of monetary unit.
--
--   **Formalization Note** The instances are related by `I'.budget = s * I.budget` and `∀ p, I'.cost p = s * I.cost p`; approvals play no role here. Payments and budgets are scaled pointwise (`fun i => s * π i`).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 7 (pre-allocation / rebalancing process) and Definition 9 (minimum voter budget share), Section 4.

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

namespace MixedPB

theorem preallocation_invariant_under_change_of_currency {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (hbud : I'.budget = s * I.budget)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (P₀ : Finset P) (α αM : ℝ)
    (π b : Fin n → ℝ) :
    (PaymentFeasible I' P₀ (fun i => s * π i) ↔ PaymentFeasible I P₀ π) ∧
    (IsRebalanced I' α (fun i => s * π i) (fun i => s * b i) ↔ IsRebalanced I α π b) ∧
    (IsPreallocationProfile I' P₀ α (fun i => s * π i) (fun i => s * b i) ↔
      IsPreallocationProfile I P₀ α π b) ∧
    (IsMinimumVoterBudgetShare I' (fun i => s * π i) (fun i => s * b i) αM ↔
      IsMinimumVoterBudgetShare I π b αM) := by sorry

end MixedPB
