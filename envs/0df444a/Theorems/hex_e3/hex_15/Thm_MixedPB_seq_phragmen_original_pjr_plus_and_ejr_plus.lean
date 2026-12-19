-- Prove2me | Theorems.hex_e3.hex_15.Thm_MixedPB_seq_phragmen_original_pjr_plus_and_ejr_plus
-- name    : MixedPB.seq_phragmen_original_pjr_plus_and_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:25:38.454919+00:00
-- url     : https://prove2.me/theorems/e31546fa-2c34-5eb5-9f63-89007ed299fa
-- title:
--   Original Seq-Phragmén: PJR+ and $1/n$-EJR+ up to any project
-- statement:
--   Proportionality guarantees for the *original* Sequential Phragmén rule in participatory budgeting.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Let $Q$ be the outcome of any run of the original Sequential Phragmén rule with budget $B$, started from zero loads and the empty set. Write $\mu_i(Q)=c(Q\cap A_i)$. Then:
--
--   1. **PJR+ up to any project.** For every nonempty group $N'$ and every project $p\notin Q$ approved by all of $N'$,
--   $$
--   \frac{|N'|\,B}{n}<c\Big(\big\{q\in Q: q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p).
--   $$
--   2. **$\tfrac1n$-EJR+ up to any project.** For every nonempty $N'$ and every commonly approved $p\notin Q$, some $i\in N'$ satisfies
--   $$
--   \frac1n\cdot\frac{|N'|\,B}{n}<\mu_i(Q)+c(p).
--   $$
--
--   These are the known guarantees for the adapted rule of the paper, transferred to the original rule. This is possible because the two rules have identical runs when there is no pre-selection.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen, original rule); PJR+ / EJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_original_pjr_plus_and_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓf : Fin n → ℝ) (Q : Finset P)
    (hQ : SeqPhragmenOrigRun I I.budget (fun _ => 0) ∅ ℓf Q) :
    (∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    EJRPlus I (1 / (n : ℝ)) Q := by sorry

end MixedPB
