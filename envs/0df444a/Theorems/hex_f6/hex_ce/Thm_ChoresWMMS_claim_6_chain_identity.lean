-- Prove2me | Theorems.hex_f6.hex_ce.Thm_ChoresWMMS_claim_6_chain_identity
-- name    : ChoresWMMS.claim_6_chain_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:49:52.57949+00:00
-- url     : https://prove2.me/theorems/f6ceb494-38de-5b98-9953-9f153e442238
-- title:
--   Claim 6 chain: $(L_i+n_i)w_i+\sum_{q=i+1}^{p-1}n_qw_q=\sum_{q<p}W_q$
-- statement:
--   This is the last part of the chain of inequalities in the proof of Claim 6 (Section 4.2, p. 13). There the paper bounds the proxy cost of a prefix from below:
--   $$
--   \Big(\frac{\sum_{q<i}W_q}{w_i}+n_i\Big)w_i+n_{i+1}w_{i+1}+\dots+n_{p-1}w_{p-1}\ \ge\ \sum_{q=1}^{p-1}W_q .
--   $$
--   The theorem shows that this step is in fact an equality.
--
--   Let the groups be $G_1,\dots,G_k$, with positive group weights $w_1>\dots>w_k$, sizes $n_q$, totals $W_q=n_qw_q$, and thresholds $L_i=(\sum_{q<i}W_q)/w_i$. For group indices $1\le i<p$ with $i\le k$:
--
--   1. $L_i\,w_i=W_1+\dots+W_{i-1}$;
--   2. the identity
--   $$
--   (L_i+n_i)\,w_i+\sum_{q=i+1}^{p-1}n_q\,w_q=\sum_{q=1}^{p-1}W_q
--   $$
--   holds.
--
--   Item 2 says that the proxy cost $v^\star_i$, which equals $w_i$ on the first $L_i+n_i$ items and $w_q$ on the next $n_q$ items for $q=i+1,\dots,p-1$, accumulates exactly the total weight of the groups $G_1,\dots,G_{p-1}$.
--
--   **Formalization Note** Only positivity of the weights (`I.Valid`) is assumed, which makes $w_i\neq0$. $L_i$ is the real number `threshold I i`; no integrality is needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 13: '... >= (sum_{q<i} W_q / w_i + n_i) w_i + n_{i+1} w_{i+1} + ... + n_{p-1} w_{p-1} >= sum_{q=1}^{p-1} W_q.' with L_r = sum_{j<r} W_j / w_r (p. 9).

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_chain_identity {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid)
    (i p : ℕ) (hi1 : 1 ≤ i) (hip : i < p) (hik : i ≤ numGroups I) :
    threshold I i * groupWeight I i = ∑ q ∈ Ico 1 i, groupTotal I q ∧
    (threshold I i + groupSize I i) * groupWeight I i +
        ∑ q ∈ Ico (i + 1) p, (groupSize I q : ℝ) * groupWeight I q =
      ∑ q ∈ Ico 1 p, groupTotal I q := by sorry

end ChoresWMMS
