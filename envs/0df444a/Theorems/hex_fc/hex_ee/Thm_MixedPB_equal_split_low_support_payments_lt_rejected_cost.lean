-- Prove2me | Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
-- name    : MixedPB.equal_split_low_support_payments_lt_rejected_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:25:54.983913+00:00
-- url     : https://prove2.me/theorems/fcee24e2-806a-5a02-b7aa-00fab3607869
-- title:
--   After Greedy, Equal-Split charges less than $c(p)$ for projects less popular than a rejected $p$
-- statement:
--   **After Greedy, Equal-Split charges less than $c(p)$ in total for projects less popular than a rejected project $p$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G$ from $S_0$, where $c(S_0)\le B_G$, and let $P_0$ be its outcome. Let $p\notin P_0$ and
--   $$
--   \mathrm{Low}_p=\{q\in P_0\setminus S_0 : |N_q|<|N_p|\}.
--   $$
--   Under the Equal-Split pre-allocation method, voter $i$ pays $c(q)/|N_q|$ for each project $q\in P_0\cap A_i$. The total charged to all voters for projects in $\mathrm{Low}_p$ satisfies
--   $$
--   \sum_{i\in N}\ \sum_{q\in \mathrm{Low}_p\cap A_i}\frac{c(q)}{|N_q|}\;<\;c(p).
--   $$
--
--   Equal-Split charges a voter more per unit of cost satisfaction than $1/|N_p|$ only for projects with fewer than $|N_p|$ supporters. This lemma bounds the total of these "overpayments" by the cost of a single rejected project. That is the quantity the (flawed) proof of Theorem 3 needs to control. Any group of supporters of $p$ is overcharged in total by less than $c(p)$, no matter how the charges are distributed among its members.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, proof of Theorem 3 (Appendix A); Equal-Split method, Section 4 (Method 3)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_low_support_payments_lt_rejected_cost {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (S₀ P₀ : Finset P)
    (h : IsGreedyOutcome I v B_G S₀ P₀) (h0 : costSet I S₀ ≤ B_G) (p : P) (hp : p ∉ P₀) :
    ∑ i : Fin n, ∑ q ∈ ((P₀ \ S₀).filter fun q => (supporters I q).card < (supporters I p).card)
        ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) < I.cost p := by sorry

end MixedPB
