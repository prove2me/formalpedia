-- Prove2me | Theorems.hex_f9.hex_d8.Thm_MixedPB_seq_phragmen_voter_load_increase_le_cost_satisfaction
-- name    : MixedPB.seq_phragmen_voter_load_increase_le_cost_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:35:40.01077+00:00
-- url     : https://prove2.me/theorems/f9d89afa-5ea7-59a2-bbd5-233c64020621
-- title:
--   Seq-Phragmén: load increase is bounded by gained cost satisfaction
-- statement:
--   This lemma bounds each voter's load in the adapted Sequential Phragmén rule of Appendix E.
--
--   Consider a run of the adapted rule with budget $B$. It starts from voter loads $(\ell_i)_{i\in N}$ and a selected set $S$, and ends with loads $(\ell^f_i)_{i\in N}$ and outcome $T\supseteq S$. Then for every voter $i$,
--
--   $$
--   \ell_i \;\le\; \ell^f_i \;\le\; \ell_i + c\big((T\setminus S)\cap A_i\big).
--   $$
--
--   In words, loads never decrease, and voter $i$'s load grows by at most the total cost of the newly selected projects that $i$ approves. A voter who approves none of the newly bought projects keeps their initial load.
--
--   Each purchase of a project $p$ at time $t$ raises the load of a supporter $i\in N_p$ by $\max(0,t-\ell_i)$. Summed over all supporters, these increments equal $c(p)$, so a single voter's share of a purchase is at most $c(p)$. Applied with initial loads $\pi$ (the stage-(1) payments of a pre-allocation method) and $S=P_0$, the lemma shows that a voter's final load is at most $\pi_i$ plus the cost satisfaction they gain in stage (2).
--
--   **Formalization Note** The run relation is `SeqPhragmenRun` from the definition module `Def_MixedPB_SeqPhragmen`, and $c((T\setminus S)\cap A_i)$ is `costSatisfaction I i (T \ S)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmén paragraph: load update ell_i = b_i for paying voters, adapted affordability sum max(0, b_i - ell_i) = c(p))

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_voter_load_increase_le_cost_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ)
    (T : Finset P) (h : SeqPhragmenRun I B ℓ S ℓf T) (i : Fin n) :
    ℓ i ≤ ℓf i ∧ ℓf i ≤ ℓ i + costSatisfaction I i (T \ S) := by sorry

end MixedPB
