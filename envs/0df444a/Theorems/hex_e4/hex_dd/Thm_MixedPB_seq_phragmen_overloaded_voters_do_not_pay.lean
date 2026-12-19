-- Prove2me | Theorems.hex_e4.hex_dd.Thm_MixedPB_seq_phragmen_overloaded_voters_do_not_pay
-- name    : MixedPB.seq_phragmen_overloaded_voters_do_not_pay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:23:34.167481+00:00
-- url     : https://prove2.me/theorems/e4dd9dc6-bfb0-560d-acbf-6d3b3806a937
-- title:
--   Sequential Phragmén: voters loaded beyond the current time do not pay
-- statement:
--   In the [adapted Sequential Phragmén rule](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219), a voter whose load already reaches the current time contributes nothing (Appendix E).
--
--   Let $(\ell_i)_{i\in N}$ be voter loads, $p$ a project with supporter set $N_p$, and $t$ a time. Then:
--
--   1. If $t\le\ell_i$, buying $p$ at time $t$ leaves voter $i$'s load unchanged: $\ell'_i=\ell_i$.
--   2. The amount earned by the supporters of $p$ at time $t$ comes only from voters whose load is below $t$:
--   $$
--   \sum_{i\in N_p}\max(0,\,t-\ell_i)=\sum_{i\in N_p,\ \ell_i<t}(t-\ell_i).
--   $$
--
--   This formalizes the paper's remark that "the budget of a voter $i$ that already spent $\ell_i$ on pre-selected projects will not increase until time $t=\ell_i$. For any time $t<\ell_i$, this voter can not contribute to buying any project." It also explains the purpose of the cutoff: voters who paid much for pre-selected projects are not counted negatively against the other supporters.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Sequential Phragmén' ('Intuitively, this means that the budget of a voter i that already spent l_i on pre-selected projects will not increase until time t = l_i. For any time t < l_i, this voter can not contribute to buying any project.')

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem seq_phragmen_overloaded_voters_do_not_pay {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    (∀ i, t ≤ ℓ i → phragmenUpdate I ℓ p t i = ℓ i) ∧
    phragmenEarned I ℓ p t = ∑ i ∈ (supporters I p).filter (fun i => ℓ i < t), (t - ℓ i) := by sorry

end MixedPB
