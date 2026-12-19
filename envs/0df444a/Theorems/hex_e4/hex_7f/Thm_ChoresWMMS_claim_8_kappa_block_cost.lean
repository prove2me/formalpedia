-- Prove2me | Theorems.hex_e4.hex_7f.Thm_ChoresWMMS_claim_8_kappa_block_cost
-- name    : ChoresWMMS.claim_8_kappa_block_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:03:01.266642+00:00
-- url     : https://prove2.me/theorems/e47fa6f0-3619-522b-a074-6e79ec83a9dd
-- title:
--   Claim 8: $v^\star_r\equiv w_r$ on $[1,L_r]$, so $v^\star_r([d+1,L_r])=(L_r-d)\,w_r=Z^1$
-- statement:
--   This formalizes the cost of the $\kappa$-labelled block in the proof of Claim 8 (Appendix B.2, pp. 30–31). There the items $[d_{r_j}+1,L_{r_j}]$ "are labeled $\kappa$" and assigned cost $v^\star_{r_j}(e)$, and "$Z^1_j=(L_{r_{j+1}}-d_{r_{j+1}})\cdot w_{r_{j+1}}$, which is the total cost of $S^1_{j+1,\kappa}$".
--
--   Let the groups have weights $w_q$, sizes $n_q$, and thresholds $L_r=(W_1+\dots+W_{r-1})/w_r$. Let $v^\star_r$ be the proxy cost of group $r\le k$, and suppose $L_r$ is a natural number. Then:
--
--   1. $v^\star_r(e_h)=w_r$ for every index $h\le L_r$;
--   2. for every $d\le L_r$,
--   $$
--   v^\star_r([d+1,L_r])=\sum_{h=d+1}^{L_r}v^\star_r(e_h)=(L_r-d)\,w_r .
--   $$
--
--   With $r=r_{j+1}$ and $d=d_{r_{j+1}}$, which satisfies $d\le L$ by `ChoresWMMS.d_le_L`, item 2 is exactly the paper's $Z^1_j$. In canonical instances $L_r$ is a natural number by `ChoresWMMS.threshold_nat`.
--
--   **Formalization Note** $v^\star_r([a,b])$ is `proxySum I r a b`, and $L_r$ is passed as `L : ℕ` with `threshold I r = L`. No assumption on the instance is needed beyond $r\le k$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix B.2 (Proof of Claim 8), pp. 30-31: 'In round j, every item e in S_j is assigned cost v*_{r_j}(e). The items in [d_{r_j}+1, L_{r_j}] are labeled kappa; denote this set by S^1_{j,kappa}.' and 'let Z^1_j = (L_{r_{j+1}} - d_{r_{j+1}}) w_{r_{j+1}}, which is the total cost of S^1_{j+1,kappa}.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_8_kappa_block_cost {n m : ℕ} (I : Instance (Fin n) (Fin m)) (r : ℕ)
    (hrk : r ≤ numGroups I) (L : ℕ) (hL : threshold I r = L) (d : ℕ) (hd : d ≤ L) :
    (∀ h : ℕ, h ≤ L → proxyCost I r h = groupWeight I r) ∧
    proxySum I r (d + 1) L = ((L - d : ℕ) : ℝ) * groupWeight I r := by sorry

end ChoresWMMS
