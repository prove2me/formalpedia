-- Prove2me | Theorems.hex_e1.hex_8f.Thm_MixedPB_equal_split_payment_le_of_support_ge
-- name    : MixedPB.equal_split_payment_le_of_support_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:40:32.285818+00:00
-- url     : https://prove2.me/theorems/e18ff6a1-0e61-5b7d-8d67-87103ade3803
-- title:
--   Equal-Split charges at most 1/k per unit on projects with >= k supporters
-- statement:
--   **Equal-Split charges at most $1/k$ per unit satisfaction on widely supported projects.**
--
--   Fix a PB instance with voters $N$, project costs $c(q)>0$, approval sets $A_i$, and supporter sets $N_q$, with cost satisfaction $u_i(S)=c(S\cap A_i)$. Under the Equal-Split method, voter $i$ pays for the pre-selected projects $P_0$ the amount
--
--   $$
--   \pi_i=\sum_{q\in P_0\cap A_i}\frac{c(q)}{|N_q|}.
--   $$
--
--   If $k\ge1$ and every $q\in P_0$ has at least $k$ supporters, then for every voter $i$
--
--   $$
--   \pi_i\ \le\ \frac{u_i(P_0)}{k}.
--   $$
--
--   This is the remark in the proof of Theorem 3 that, "whenever a voter funded projects from $P_0'$ during the pre-allocation, they must have spent at most $1/|N_p|\le1/|N'|$ per unit satisfaction". There, the projects of $P_0'$ come from [greedy_rejection_witness](p2m:theorem/26a148ab-4668-5b03-b926-41822c40bf92) and have $|N_{q}|\ge|N_p|$. It is the Equal-Split counterpart of [value_based_cost_payment_le_of_support_ge](p2m:theorem/516474a4-dc42-5edc-a4b3-9d3e65736a76).
--
--   **Formalization Note** Uses `equalSplitPayment`, `supporters`, and `voterSatisfaction` (with $\mu=c$) from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 3 (voters funding P0' during pre-allocation spend at most 1/|N_p| <= 1/|N'| per unit satisfaction); Section 3, Method 3 (Equal-Split)

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Equal-Split charges at most `1 / k` per unit of cost satisfaction on widely supported
projects (proof of Theorem 3): if every project of `P₀` has at least `k ≥ 1` supporters, then
each voter's Equal-Split payment for `P₀` is at most `c(A_i ∩ P₀) / k`. -/
theorem equal_split_payment_le_of_support_ge {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (k : ℕ) (hk : 0 < k)
    (hsupp : ∀ q ∈ P₀, k ≤ (supporters I q).card) (i : Fin n) :
    equalSplitPayment I P₀ i ≤ voterSatisfaction I I.cost i P₀ / k := by sorry

end MixedPB
