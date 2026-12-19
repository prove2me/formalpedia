-- Prove2me | Theorems.hex_f5.hex_35.Thm_ChoresWMMS_agent_addition_monotone
-- name    : ChoresWMMS.agent_addition_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:04:09.115267+00:00
-- url     : https://prove2.me/theorems/f53533d6-e59a-5a27-bd5e-a49843997720
-- title:
--   Adding agents never increases $\mathrm{WMMS}_i/w_i$
-- statement:
--   The lower-bound constructions of Section 5 (Theorems 4 and 5, pp. 15–18) are families indexed by the number of agents, and the paper notes (Section 1.1, p. 3) that "this lower bound of 2 holds as the number of agents becomes very large". This lemma records how an individual agent's normalized share reacts to adding agents: it can only decrease.
--
--   Let $I=(N,M,w,v)$ and $I'=(N',M,w',v')$ be instances on the same items, and let $g:N\hookrightarrow N'$ embed the old agents into the new agent set, preserving weights: $w'_{g(j)}=w_j$. Suppose all new weights are positive. Fix an old agent $a_i$ whose costs are nonnegative and unchanged, $v'_{g(i)}=v_i$. Then
--   $$
--   \frac{\mathrm{WMMS}_{g(i)}(I')}{w'_{g(i)}}\ \le\ \frac{\mathrm{WMMS}_i(I)}{w_i}.
--   $$
--
--   Equivalently, since $w'_{g(i)}=w_i$, $\mathrm{WMMS}_{g(i)}(I')\le\mathrm{WMMS}_i(I)$. Adding agents (with any positive weights) gives $a_i$ more bundles to spread her chores over, so her maximin share can only shrink.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1 (definition of WMMS), p. 5; Section 1.1 ('This lower bound of 2 holds as the number of agents becomes very large'), p. 3; Section 5, pp. 15-18.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem agent_addition_monotone {N N' M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype N']
    [DecidableEq N'] [Nonempty N'] [Fintype M] [DecidableEq M] (I : Instance N M)
    (I' : Instance N' M) (g : N → N') (hg : Function.Injective g)
    (hw : ∀ j, I'.w (g j) = I.w j) (hpos' : ∀ j', 0 < I'.w j') (i : N)
    (hv : ∀ e, I'.v (g i) e = I.v i e) (hnn : ∀ e, 0 ≤ I.v i e) :
    WMMS I' (g i) / I'.w (g i) ≤ WMMS I i / I.w i := by sorry

end ChoresWMMS
