-- Prove2me | Theorems.hex_e0.hex_58.Thm_ChoresWMMS_zero_items_wmms_invariant
-- name    : ChoresWMMS.zero_items_wmms_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:42:16.119738+00:00
-- url     : https://prove2.me/theorems/e058b857-407a-59aa-964b-9a92005917d4
-- title:
--   Adding items worthless to $a_i$ leaves $\mathrm{WMMS}_i$ unchanged
-- statement:
--   The reduction to canonical instances (Appendix A.1, pp. 26–28) repeatedly adds auxiliary items for one agent that every other agent values at zero. These are the items $M^2_i$ in step $I_1\to I_2$ and $M^4_{i,j}$ in step $I_3\to I_4$. The paper's argument relies on the remark that such items "created for other agents can be distributed arbitrarily, since $a_i$ assigns value zero to them". This lemma makes that remark precise.
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M',w,v')$ have the same weights. Let $f:M\hookrightarrow M'$ be an injection embedding the old items into the new item set. Fix an agent $a_i$ and assume
--
--   1. $v'_i(f(e))=v_i(e)$ for every $e\in M$ (old items keep their cost for $a_i$), and
--   2. $v'_i(e')=0$ for every $e'\in M'\setminus f(M)$ (all added items are worthless to $a_i$).
--
--   Then
--   $$
--   \mathrm{WMMS}_i(I')=\mathrm{WMMS}_i(I).
--   $$
--
--   Combined with the compensating items for $a_i$ herself, this is how the paper shows $\mathrm{WMMS}_i(I_2)=\mathrm{WMMS}_i(I_1)$ and $\mathrm{WMMS}_i(I_4)=\mathrm{WMMS}_i(I_3)$.
--
--   **Formalization Note** No sign condition on the costs is needed, and the weights need not be positive. Allocations of $M'$ restrict along $f$, and allocations of $M$ extend to $M'$ by sending all new items to an arbitrary agent.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1: step I1 -> I2 ('with items in M2 \ M2_i arbitrarily distributed'), p. 27, and step I3 -> I4 ('compensating items created for other agents can be distributed arbitrarily, since a_i assigns value zero to them'), p. 28.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem zero_items_wmms_invariant {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : Instance N M)
    (I' : Instance N M') (f : M → M') (hf : Function.Injective f)
    (hw : I'.w = I.w) (i : N) (hv : ∀ e, I'.v i (f e) = I.v i e)
    (hz : ∀ e', e' ∉ Set.range f → I'.v i e' = 0) :
    WMMS I' i = WMMS I i := by sorry

end ChoresWMMS
