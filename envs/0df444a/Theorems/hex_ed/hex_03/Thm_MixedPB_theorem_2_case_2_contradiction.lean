-- Prove2me | Theorems.hex_ed.hex_03.Thm_MixedPB_theorem_2_case_2_contradiction
-- name    : MixedPB.theorem_2_case_2_contradiction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:07:50.407079+00:00
-- url     : https://prove2.me/theorems/ed03254d-7d6f-5ef4-91ca-19877fbb9dd5
-- title:
--   Theorem 2, Case 2: closing contradiction (claims (2)-(4))
-- statement:
--   **Theorem 2, Case 2: the closing contradiction.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B$, project costs $c(p)>0$, approval sets $A_i$, and supporter sets $N_p$, with cost satisfaction $u_i(S)=c(S\cap A_i)$. Let $P_0'$ be a set of projects, $v^{*\prime}$ any threshold value, and $\pi'$ the Value-Based payments for $P_0'$:
--
--   $$
--   \pi'_i=\sum_{q\in P_0'\cap A_i}\frac{c(q)}{\max\{|N_q|,v^{*\prime}\}} .
--   $$
--
--   Let $N'$ be a nonempty group of voters and $p$ a project. The following cannot all hold.
--
--   1. Every $q\in P_0'$ has $|N_q|\ge|N'|$.
--   2. $b'$ is a nonnegative MES budget profile with $\sum_i b'_i=\alpha'B$, and $\alpha'B<c(p)$.
--   3. Every voter's endowment satisfies $\pi'_i+b'_i\ge\beta'$.
--   4. $c(A_i\cap P_0')+c(p)\le|N'|\,\beta'$ for every $i\in N'$.
--
--   In Case 2 of the proof of Theorem 2 ($|N_p|>v^*$), the pre-selected set is replaced by $P_0'\subseteq P_0$ with $c(P_0')+c(p)>B_{\text{MES}}$, which gives (2) with $\alpha'B=B_{\text{MES}}-c(P_0')$. Condition (1) comes from the threshold rule, and (3)-(4) with $\beta'=\alpha'_vB/n$ come from claims (1)-(2). The paper's claims (2), (3) and (4) then combine to the contradiction stated here.
--
--   **Formalization Note** Uses `valueBasedPayment` (with $\mu=c$), `supporters`, and `voterSatisfaction` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 2 (|N_p| > v*), claims (2), (3), (4) and the final contradiction

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- The closing contradiction of Case 2 in the proof of Theorem 2 (claims (2)-(4)): Value-Based
payments (cost satisfaction) for a set `P₀'` whose projects all have at least `|N'|` supporters,
nonnegative MES budgets `b'` summing to `α' B < c(p)`, endowments at least `β'`, and
`c(A_i ∩ P₀') + c(p) ≤ |N'| β'` for all `i` in a nonempty group `N'`, cannot coexist. -/
theorem theorem_2_case_2_contradiction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀' : Finset P) (vstar' α' β' : ℝ) (b' : Fin n → ℝ) (p : P)
    (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (hsupp : ∀ q ∈ P₀', N'.card ≤ (supporters I q).card)
    (hb0 : ∀ i, 0 ≤ b' i) (hbsum : ∑ i, b' i = α' * I.budget)
    (hend : ∀ i, β' ≤ valueBasedPayment I I.cost P₀' vstar' i + b' i)
    (hp : α' * I.budget < I.cost p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i P₀' + I.cost p ≤ (N'.card : ℝ) * β') :
    False := by sorry

end MixedPB
