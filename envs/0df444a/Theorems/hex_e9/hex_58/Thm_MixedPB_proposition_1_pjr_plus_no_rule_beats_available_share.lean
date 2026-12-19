-- Prove2me | Theorems.hex_e9.hex_58.Thm_MixedPB_proposition_1_pjr_plus_no_rule_beats_available_share
-- name    : MixedPB.proposition_1_pjr_plus_no_rule_beats_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:55:51.25663+00:00
-- url     : https://prove2.me/theorems/e9587e1a-3e6b-5b16-afce-d762c2d526f4
-- title:
--   Proposition 1 for PJR+: no rule beats its available budget share
-- statement:
--   This is the PJR+ analogue of Proposition 1: no rule can guarantee PJR+ for more than its available budget share.
--
--   Let $0\le\alpha<1$ and $\alpha'>\alpha$. There exist an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) and a pre-selected set $P_0$ with $c(P_0)=(1-\alpha)B$, so that a rule extending $P_0$ has available budget share $\alpha$, with the following property. *Every* feasible outcome $Q\supseteq P_0$ (with $c(Q)\le B$) violates $\alpha'$-budget PJR+ up to any project: some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$ satisfy
--
--   $$
--   c\Big(\big\{q\in Q:q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p)\;\le\;\frac{\alpha'\,|N'|\,B}{n}.
--   $$
--
--   A witness takes $B=1$ and $n$ large enough that $\alpha'(n-1)/n>\alpha$. The pre-selected project costs $1-\alpha$ and is approved by voter $1$ alone. A second project of cost $\alpha'(n-1)/n>\alpha$ is approved by the other $n-1$ voters and can no longer be afforded.
--
--   The guarantee of $(1-\alpha_G)$-budget PJR+ for Greedy followed by Sequential Phragmén is therefore optimal in its budget share.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 1 (stated there for efficiency up to one project and EJR+ up to any project); PJR+ variant; PJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem proposition_1_pjr_plus_no_rule_beats_available_share (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hαα : α < α') :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      costSet I P₀ = (1 - α) * I.budget ∧
      ∀ Q : Finset (Fin m), P₀ ⊆ Q → costSet I Q ≤ I.budget →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α' * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
