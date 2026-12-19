-- Prove2me | Theorems.hex_f3.hex_4f.Thm_ChoresWMMS_two_chores_efx_one_each
-- name    : ChoresWMMS.two_chores_efx_one_each
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:33:28.80655+00:00
-- url     : https://prove2.me/theorems/f34fab39-6d21-5335-b934-dd7a0e7aa866
-- title:
--   Two chores, two agents: weighted EFX iff one item each; one item each is PROPX
-- statement:
--   This formalizes footnote 1 of the introduction (p. 2) together with the PROPX part of the Table 1 discussion. Footnote 1 says that the statement "any EF1 allocation has to allocate one item to each agent" is "also true for the stronger notion of envy-freeness up to any item (EFX)". The Table 1 discussion says that "allocating item $e_1$ to $a_2$ and $e_2$ to $a_1$ is considered fair according to all the criteria of EF1, APS, PROPX, and CS".
--
--   Consider two agents $a_1,a_2$ with positive weights $w_1,w_2$ and two chores $e_1,e_2$ with positive costs $v_i(e)>0$. This covers both valuation profiles of Table 1 for $0<\epsilon<1$. For an allocation $(A_1,A_2)$:
--
--   1. **Weighted EFX for chores.** The allocation is weighted EFX if, for all agents $i\ne j$ and every item $e\in A_i$,
--   $$
--   \frac{v_i(A_i\setminus\{e\})}{w_i}\le\frac{v_i(A_j)}{w_j}.
--   $$
--   The allocation is weighted EFX if and only if each agent receives exactly one item.
--
--   2. **Weighted PROPX.** If each agent receives exactly one item, then for every agent $i$ and every $e\in A_i$,
--   $$
--   v_i(A_i\setminus\{e\})\le w_i\,v_i(M).
--   $$
--
--   Thus in Table 1 the allocations giving one item to each agent satisfy EFX and PROPX, while giving both items to $a_1$ violates EFX. This holds even in the right profile, where $a_1$'s weight $1-\epsilon$ is almost everything. The unique WMMS allocation of that profile gives both items to $a_1$. This is the paper's motivation for WMMS.
--
--   **Formalization Note** Agents and items are `Fin 2`. An allocation is a map `A : Fin 2 → Fin 2` from items to agents, and "each agent receives exactly one item" is `A 0 ≠ A 1`. The PROPX right-hand side uses the unnormalized form $w_i\,v_i(M)$, which for normalized weights is the paper's proportional share.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1, p. 2, Table 1 and footnote 1: 'This is also true for the stronger notion of envy-freeness up to any item (EFX)'; 'allocating item e1 to a2 and e2 to a1 is considered fair according to all the criteria of EF1, APS, PROPX, and CS'.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem two_chores_efx_one_each (I : Instance (Fin 2) (Fin 2)) (hw : ∀ i, 0 < I.w i)
    (hv : ∀ i e, 0 < I.v i e) (A : Fin 2 → Fin 2) :
    ((∀ i j, i ≠ j → ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j) ↔
    A 0 ≠ A 1) ∧
    (A 0 ≠ A 1 → ∀ i, ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) ≤ I.w i * I.cost i univ) := by sorry

end ChoresWMMS
