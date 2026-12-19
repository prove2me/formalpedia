-- Prove2me | Theorems.hex_fa.hex_0c.Thm_MixedPB_seq_phragmen_fails_ejr_plus_up_to_any_project
-- name    : MixedPB.seq_phragmen_fails_ejr_plus_up_to_any_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:39:13.986753+00:00
-- url     : https://prove2.me/theorems/fa0cec6c-6230-513c-ac7d-f66d294d900e
-- title:
--   Sequential Phragmén fails EJR+ up to any project
-- statement:
--   [Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) does not satisfy EJR+ up to any project, even in the standard setting without pre-selected projects (Section 6.4: "none of the above rules satisfy EJR+X").
--
--   There is a PB instance $I$ (with $n=2$ voters and $3$ projects) on which Sequential Phragmén, started from zero loads and no pre-selected projects with budget $B$, has an outcome, and every outcome $Q$ violates EJR+ up to any project ($\alpha=1$). That is, for some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$,
--
--   $$
--   c(A_i\cap Q)+c(p)\le\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   **The instance.** Take $B=8$. Voter $1$ approves $a$ (cost $1$) and $c$ (cost $6$); voter $2$ approves $b$ (cost $2$) and $c$. Sequential Phragmén buys $a$ at time $1$ and then $b$ at time $2$; project $c$ would only be fully earned at time $7/2$. After that, $c$ no longer fits, because $3+6>8$. The unique outcome is $\{a,b\}$, and the whole electorate $N'=\{1,2\}$ certifies the violation with project $c$:
--
--   $$
--   1+6\le 8,\qquad 2+6\le 8.
--   $$
--
--   This contrasts with MES, whose outcomes always satisfy EJR+ up to any project.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' ('As none of the above rules satisfy EJR+X ...'); Appendix E paragraph 'Sequential Phragmén'

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

open MixedPB

namespace MixedPB

theorem seq_phragmen_fails_ejr_plus_up_to_any_project :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I 1 Q := by sorry

end MixedPB
