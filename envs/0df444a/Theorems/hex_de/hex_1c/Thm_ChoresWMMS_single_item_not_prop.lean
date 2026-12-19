-- Prove2me | Theorems.hex_de.hex_1c.Thm_ChoresWMMS_single_item_not_prop
-- name    : ChoresWMMS.single_item_not_prop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:07:11.460416+00:00
-- url     : https://prove2.me/theorems/de1c4c0e-0c51-59ff-810f-2f75011a9dbf
-- title:
--   A single chore: no allocation is PROP, but giving it to a heaviest agent is WMMS-fair
-- statement:
--   This is the example motivating WMMS in Section 2.1 (p. 5): "achieving PROP is often impossible; for example, if a single item with non-zero cost must be allocated between two agents, whichever agent receives the item, the allocation will not be PROP for her", together with the remark that "WMMS relaxes the requirement of PROP".
--
--   Let $N$ be a set of at least two agents with positive normalized weights, $\sum_{l\in N}w_l=1$, and let $M=\{e\}$ be a single item with $v_i(e)>0$ for every agent $a_i$. Recall that an allocation is PROP for agent $a_i$ if $v_i(A_i)\le w_i\cdot v_i(M)$. Then:
--
--   1. for every allocation $A$, the agent $a_i$ who receives $e$ has
--   $$v_i(A_i)=v_i(M)>w_i\cdot v_i(M),$$
--   so no allocation is PROP;
--   2. on the other hand, if $a_k$ has the largest weight, the allocation that gives $e$ to $a_k$ is WMMS-fair: $v_i(A_i)\le\mathrm{WMMS}_i$ for every agent $a_i$.
--
--   The second item shows that, unlike PROP, WMMS can always be met in this example.
--
--   **Formalization Note** The single item is the unique element `()` of `Unit`. The allocation giving the item to $a_k$ is the constant map `fun _ => k`, and "WMMS-fair" is `IsApproxWMMS I 1`. The hypothesis `Nontrivial N` encodes "at least two agents".
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, p. 5: 'achieving PROP is often impossible; for example, if a single item with non-zero cost must be allocated between two agents, whichever agent receives the item, the allocation will not be PROP for her' and 'WMMS relaxes the requirement of PROP'.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem single_item_not_prop {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Nontrivial N]
    (I : Instance N Unit) (hV : I.Valid) (hN : I.Normalized)
    (hpos : ∀ i, 0 < I.v i ()) :
    (∀ A : Unit → N, ¬ I.cost (A ()) (bundle A (A ())) ≤ I.w (A ()) * I.cost (A ()) univ) ∧
    (∀ k : N, (∀ j, I.w j ≤ I.w k) → IsApproxWMMS I 1 (fun _ => k)) := by sorry

end ChoresWMMS
