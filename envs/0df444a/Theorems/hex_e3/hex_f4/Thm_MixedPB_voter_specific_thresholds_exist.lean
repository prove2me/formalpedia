-- Prove2me | Theorems.hex_e3.hex_f4.Thm_MixedPB_voter_specific_thresholds_exist
-- name    : MixedPB.voter_specific_thresholds_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:35:01.809252+00:00
-- url     : https://prove2.me/theorems/e3f40d77-9b1e-5602-b6f3-dc8ddc6766eb
-- title:
--   Voter-specific threshold values exist
-- statement:
--   The voter-specific threshold values of Appendix C are well defined.
--
--   Let $I$ be a participatory-budgeting instance, $\mu$ satisfaction values, $B_{MES}$ an MES budget and $P_0$ the pre-selected projects. Let $v(q)=|N_q|\mu(q)/c(q)$, and call $q$ eligible if $q\notin P_0$ and $c(U(q))+c(q)\le B_{MES}$. Then there are numbers $(v_i^*)_{i\in N}$ such that for every voter $i$:
--
--   1. if $i$ approves no eligible project, then $v_i^*=0$;
--   2. otherwise $v_i^*$ is attained by some eligible project $p\in A_i$, i.e. $v(p)=v_i^*$, and $v(q)\le v_i^*$ for every eligible $q\in A_i$.
--
--   In other words,
--   $$
--   v^*_i=\max_{p\in A_i\cap (P\setminus P_0)}\{v(p)\mid c(U(p))+c(p)\le B_{MES}\},
--   $$
--   with the convention $\max\emptyset=0$, exists for every voter. This characterization is the hypothesis used by the voter-specific versions of Theorems 2 and 5.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C, definition of the per-voter threshold values v*_i; arXiv 2606.23320v2

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem voter_specific_thresholds_exist {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (pre : Finset P) :
    ∃ w : Fin n → ℝ, ∀ i,
      ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES pre p ∧ projectValue I μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I μ B_MES pre q → projectValue I μ q ≤ w i) := by sorry

end MixedPB
