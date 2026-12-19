-- Prove2me | Theorems.hex_fe.hex_cb.Thm_ChoresWMMS_claim_6_expensive_prefix
-- name    : ChoresWMMS.claim_6_expensive_prefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:00.028381+00:00
-- url     : https://prove2.me/theorems/fecbb5f2-b897-5c04-bd8a-72a78d042aa0
-- title:
--   Claim 6 step: $v_i(e_h)>w_i$ and $v^\star_i(e_h)=w_i$ for $h\le d_i$, so $v^\star_i([1,d_i])\le v_i([1,d_i])$
-- statement:
--   This is the step in the proof of Claim 6 (Section 4.2, p. 13) that the paper calls obvious: "The second inequality in the first line requires that $\sum_{q=1}^{d_i}v_i(e_q)\ge\sum_{q=1}^{d_i}v^\star_i(e_q)$, which is obvious since for each $1\le h\le d_i$, $v_i(e_h)>w_i$ while $v^\star_i(e_h)=w_i$."
--
--   Let $I$ be a canonical instance with groups $G_1,\dots,G_k$ and group weights $w_1>\dots>w_k$. Fix a group index $1\le i\le k$ and any agent $a$ with cost function $v_a$. Let
--   $$
--   d=\max\{h : v_a(e_h)>w_i\}\qquad(d=0 \text{ if no such item exists}).
--   $$
--   For the delegating agent $a=a_i$, this $d$ is $d_i$. Then:
--
--   1. $v_a(e_h)>w_i$ for every item index $1\le h\le d$;
--   2. $v^\star_i(e_h)=w_i$ for every $1\le h\le d$;
--   3. consequently,
--   $$
--   v^\star_i([1,d])=\sum_{h=1}^{d}v^\star_i(e_h)\ \le\ \sum_{h=1}^{d}v_a(e_h)=v_a([1,d]).
--   $$
--
--   Item 1 uses the identical-ordering (IDO) property of canonical instances. Item 2 uses $d\le L_i$ (`d_le_L`) together with the definition of the proxy cost on its first block $h\le L_i+n_i$ (`proxy_cost_values`).
--
--   **Formalization Note** $d$ is `lastAbove I a (groupWeight I i)`, so `lastExpensive I del i` is the special case $a=$ `del i`. The interval $[1,d]$ is `itemInterval 1 d`, and $v^\star_i([1,d])$ is `proxySum I i 1 d`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 13: 'The second inequality in the first line requires that sum_{q=1}^{d_i} v_i(e_q) >= sum_{q=1}^{d_i} v*_i(e_q), which is obvious since for each 1 <= h <= d_i, v_i(e_h) > w_i while v*_i(e_h) = w_i.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_expensive_prefix {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, e.val + 1 ≤ lastAbove I a (groupWeight I r) → groupWeight I r < I.v a e) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ lastAbove I a (groupWeight I r) →
      proxyCost I r h = groupWeight I r) ∧
    proxySum I r 1 (lastAbove I a (groupWeight I r)) ≤
      I.cost a (itemInterval 1 (lastAbove I a (groupWeight I r))) := by sorry

end ChoresWMMS
