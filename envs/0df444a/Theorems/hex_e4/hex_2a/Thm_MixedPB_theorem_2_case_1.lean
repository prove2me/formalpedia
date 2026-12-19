-- Prove2me | Theorems.hex_e4.hex_2a.Thm_MixedPB_theorem_2_case_1
-- name    : MixedPB.theorem_2_case_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:53.53981+00:00
-- url     : https://prove2.me/theorems/e42a0257-63cf-53d3-8771-f3e1ccf0a92c
-- title:
--   Theorem 2, Case 1: no EJR+ violation by projects with |N_p| <= v*
-- statement:
--   **Theorem 2, Case 1: no EJR+ violation by a project with $|N_p|\le v^*$.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, approval sets $A_i$, and supporter sets $N_p$, with cost satisfaction $u_i(S)=c(S\cap A_i)$. Fix pre-selected projects $P_0$. Let $(\pi_i)$ be the Value-Based payments with threshold value $v^*$:
--
--   $$
--   \pi_i=\sum_{p\in P_0\cap A_i}\frac{c(p)}{\max\{|N_p|,v^*\}},
--   $$
--
--   since with cost satisfaction $v(p)=|N_p|$. Let $(b_i)$ be nonnegative MES budgets such that every voter's endowment satisfies $\pi_i+b_i\ge\beta$; in the paper $\beta=\alpha_{\text{Value-Based}}B/n$. Run MES from $P_0$ with budgets $b$ until termination, with outcome $P^*$.
--
--   Then there is no project $p\notin P^*$ with $|N_p|\le v^*$ and nonempty group $N'\subseteq N_p$ such that
--
--   $$
--   c(A_i\cap P^*)+c(p)\ \le\ |N'|\,\beta\qquad\text{for all } i\in N'.
--   $$
--
--   This is Case 1 of the proof of Theorem 2, the main theoretical result of the paper (MES with Value-Based pre-allocation satisfies $\alpha_{\text{Value-Based}}$-budget EJR+ up to any project).
--
--   **Formalization Note** Uses `IsValueBasedPayment` (with $\mu=c$), `MESRun`, `MESTerminal`, and `voterSatisfaction` from the platform definitions. Here $c(A_i\cap P^*)$ is `voterSatisfaction I I.cost i P*`.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 1 (|N_p| <= v*)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 2, Case 1 (`|N_p| ≤ v*`): after Value-Based pre-allocation with cost satisfaction,
if every voter's endowment is at least `β` and MES runs to termination from the resulting
budgets, no project `p` outside the outcome with `|N_p| ≤ v*` admits a nonempty group
`N' ⊆ N_p` with `c(A_i ∩ P*) + c(p) ≤ |N'| β` for all `i ∈ N'`. -/
theorem theorem_2_case_1 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P) (π b : Fin n → ℝ) (vstar β : ℝ)
    (hVB : IsValueBasedPayment I I.cost B_MES P₀ π vstar)
    (hb0 : ∀ i, 0 ≤ b i) (hend : ∀ i, β ≤ π i + b i)
    (u : MESState n P) (hrun : MESRun I I.cost ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (hcase : ((supporters I p).card : ℝ) ≤ vstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (hN' : N' ⊆ supporters I p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i u.chosen + I.cost p ≤ (N'.card : ℝ) * β) :
    False := by sorry

end MixedPB
