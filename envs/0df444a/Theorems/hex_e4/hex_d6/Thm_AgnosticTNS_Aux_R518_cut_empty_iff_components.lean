-- Prove2me | Theorems.hex_e4.hex_d6.Thm_AgnosticTNS_Aux_R518_cut_empty_iff_components
-- name    : AgnosticTNS.Aux.R518.cut_empty_iff_components
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:40.642377+00:00
-- url     : https://prove2.me/theorems/e4d6f6fc-ad73-5956-b5cd-051d18ce34f7
-- title:
--   Empty cuts are exactly unions of connected components (Remark 5.18)
-- statement:
--   This is the cut computation behind Remark 5.18 of Caro–McHugh–Strelchuk (disconnected graphs).
--
--   Let $G=([n],E)$ be a graph and $S\subseteq[n]$, and let $\operatorname{cut}_G(S)=\{\{u,v\}\in E : u\in S,\ v\notin S\}$ be the edge cut of $S$. Then
--   $$
--   \operatorname{cut}_G(S)=\varnothing \iff S \text{ is a union of connected components of } G,
--   $$
--   that is, if and only if every vertex reachable in $G$ from a vertex of $S$ lies in $S$.
--
--   In Remark 5.18 a learning sequence for a disconnected graph is built inside each connected component, and the components are then combined by binary merges. Every set formed at these additional steps is a union of components, so by this equivalence its cut is empty and the merges contribute nothing to the rank bounds.
--
--   **Formalization Note** $\operatorname{cut}_G(S)$ is the platform definition `AgnosticTNS.cut`; reachability is Mathlib's `SimpleGraph.Reachable`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.18 (Disconnected graphs), p.47

import Mathlib
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS

namespace AgnosticTNS.Aux.R518

theorem cut_empty_iff_components {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G S = ∅ ↔ ∀ u ∈ S, ∀ v, G.Reachable u v → v ∈ S := by sorry

end AgnosticTNS.Aux.R518
