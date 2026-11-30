-- Prove2me | Theorems.hex_f4.hex_62.Thm_AgnosticTNS_Aux_CC1_cc_pos_of_connected
-- name    : AgnosticTNS.Aux.CC1.cc_pos_of_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:35:42.203286+00:00
-- url     : https://prove2.me/theorems/f4620dca-8c32-5625-8fa2-0804cf758a04
-- title:
--   Connected graphs on $n\ge3$ vertices have $\mathrm{cc}(G)\ge1$
-- statement:
--   Let $G$ be a connected simple graph on $[n]$ with $n\ge3$, and let $\mathrm{cc}(G)$ be its contraction complexity (Definition 5.4). Then
--
--   $$
--   \mathrm{cc}(G)\ \ge\ 1 .
--   $$
--
--   The first contraction of any contraction sequence merges two adjacent original vertices $u,v$. If the new vertex had degree zero, no edge would join $\{u,v\}$ to the remaining (nonempty) set of vertices, contradicting connectivity. This fact is used in the proof of Corollary 5.12 to absorb the factor $\chi^{O(C^*+1)}$ into $\chi^{O(C^*)}$.
--
--   **Formalization Note** `cc` is the `sInf` of the complexities of all contraction sequences. The proof also exhibits a contraction sequence, so the infimum is over a nonempty set.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.12, proof ("For n ≥ 3, connectivity implies C* ≥ 1"), p.45

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.CC1

theorem cc_pos_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    1 ≤ cc G := by sorry

end AgnosticTNS.Aux.CC1
