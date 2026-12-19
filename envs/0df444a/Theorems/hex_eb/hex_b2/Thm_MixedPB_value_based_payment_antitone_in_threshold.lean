-- Prove2me | Theorems.hex_eb.hex_b2.Thm_MixedPB_value_based_payment_antitone_in_threshold
-- name    : MixedPB.value_based_payment_antitone_in_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:37:50.863904+00:00
-- url     : https://prove2.me/theorems/ebb25daf-f82f-58e8-9d77-1150270ceff9
-- title:
--   Value-Based payments are antitone in the threshold value
-- statement:
--   Value-Based payments decrease as the threshold value increases.
--
--   Let $I$ be a participatory-budgeting instance with positive satisfaction values $\mu$ and pre-selected projects $P_0$, and let $v(q)=|N_q|\mu(q)/c(q)$. For a threshold $t$, the Value-Based payment of voter $i$ is
--   $$
--   \pi_i(t)=\sum_{q\in P_0\cap A_i}\frac{\mu(q)}{\max\{v(q),t\}} .
--   $$
--   If $t\le t'$, then
--   $$
--   \pi_i(t')\le\pi_i(t)\qquad\text{for every voter } i.
--   $$
--
--   Combined with the monotonicity of the threshold value in the MES budget, this explains why the ex-ante budget-increase variant (Appendix D) can *lower* the Value-Based payments of supporters of pre-selected projects. As a consequence it can lower the minimum voter budget share, as in the paper's example where it drops from $1$ to $0.605$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Value-Based method (payments mu(p)/max{v(p), v*}, Section 5 and 7.2) and Appendix D (ex-ante budget increase); arXiv 2606.23320v2

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem value_based_payment_antitone_in_threshold {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (pre : Finset P)
    (v v' : ℝ) (hvv' : v ≤ v') (i : Fin n) :
    valueBasedPayment I μ pre v' i ≤ valueBasedPayment I μ pre v i := by sorry

end MixedPB
