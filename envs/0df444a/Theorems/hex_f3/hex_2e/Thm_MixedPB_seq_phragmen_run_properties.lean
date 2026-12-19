-- Prove2me | Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
-- name    : MixedPB.seq_phragmen_run_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:03:03.70424+00:00
-- url     : https://prove2.me/theorems/f32ec11d-4069-55e0-a460-930a22da8a60
-- title:
--   Adapted Sequential Phragmén is feasible, exhaustive, and budget-balanced
-- statement:
--   Basic properties of every run of the [adapted Sequential Phragmén rule](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) (Appendix E).
--
--   Suppose a run of adapted Sequential Phragmén with budget $B$ starts from loads $\ell$ and selected set $S$, and ends with loads $\ell^f$ and outcome $T$. Then:
--
--   1. **Extension:** $S\subseteq T$. The rule only adds projects.
--   2. **Feasibility:** if $c(S)\le B$, then $c(T)\le B$.
--   3. **Exhaustiveness:** $T$ is exhaustive at $B$, i.e. $B<c(T)+c(p)$ for every $p\notin T$. Every project has at least one supporter, so the second stopping condition only applies when no project is affordable.
--   4. **Monotone loads:** $\ell_i\le\ell^f_i$ for every voter $i$.
--   5. **Budget balance:** the selected projects' costs are exactly distributed as load,
--   $$
--   \sum_{i\in N}\ell^f_i=\sum_{i\in N}\ell_i+c(T)-c(S).
--   $$
--
--   In particular, adapted Sequential Phragmén started from pre-allocation payments for a feasible pre-selected set $P_0$ is a feasible, exhaustive completion of $P_0$. So it can serve as an exhaustive rule in a mixed rule, as the paper uses it in the experiments of Section 6.4 and Appendix G.5.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (process continues until an exhaustive outcome is reached; loads of paying voters updated)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem seq_phragmen_run_properties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓ ℓf : Fin n → ℝ) (S T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧ ExhaustiveAt I B T ∧
    (∀ i, ℓ i ≤ ℓf i) ∧ ∑ i, ℓf i = ∑ i, ℓ i + (costSet I T - costSet I S) := by sorry

end MixedPB
