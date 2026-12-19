-- Prove2me | Theorems.hex_f7.hex_f8.Thm_MixedPB_seq_phragmen_equal_split_loads_distribute_outcome_cost
-- name    : MixedPB.seq_phragmen_equal_split_loads_distribute_outcome_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:21.590147+00:00
-- url     : https://prove2.me/theorems/f7f8acec-c5bc-534d-b44a-9723af054370
-- title:
--   Sequential Phragmén with Equal-Split loads distributes the full outcome cost
-- statement:
--   In the experiments of Section 6.4, [Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) is adapted to a pre-selected set $P_0$ by giving each voter the Equal-Split share of the pre-selected projects as initial load (equivalently, a negative initial budget):
--
--   $$
--   \pi_i=\sum_{p\in A_i\cap P_0}\frac{c(p)}{|N_p|}.
--   $$
--
--   We show that with these initial loads, the whole cost of the final outcome, pre-selected projects included, is distributed exactly among the voters as load.
--
--   Let $P^*$ be any outcome of adapted Sequential Phragmén with budget $B$, pre-selected set $P_0$, and initial loads $\pi$. Then there is a run from $(\pi,P_0)$ to $P^*$ with final loads $\ell^f$ such that:
--
--   1. $\displaystyle\sum_{i\in N}\ell^f_i=c(P^*)$;
--   2. $\pi_i\le\ell^f_i$ for every voter $i$;
--   3. $P_0\subseteq P^*$ and $P^*$ is exhaustive at $B$.
--
--   So the adapted rule continues the Equal-Split accounting seamlessly: every project in the final outcome, whether chosen earlier (for instance by Greedy) or by Sequential Phragmén, is paid for in full by its supporters.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' (adapt SeqPhragmen by splitting the cost of P0 equally among supporters, giving each voter a negative initial budget of -sum_{p in A_i cap P0} c(p)/|N_p|); Appendix E

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

open MixedPB

namespace MixedPB

theorem seq_phragmen_equal_split_loads_distribute_outcome_cost {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P)
    (h : IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Pstar) :
    ∃ ℓf : Fin n → ℝ, SeqPhragmenRun I B (equalSplitPayment I P₀) P₀ ℓf Pstar ∧
      ∑ i, ℓf i = costSet I Pstar ∧ (∀ i, equalSplitPayment I P₀ i ≤ ℓf i) ∧
      P₀ ⊆ Pstar ∧ ExhaustiveAt I B Pstar := by sorry

end MixedPB
