-- Prove2me | Theorems.hex_ef.hex_bc.Thm_IdentifyControl_VCG_claim_4_5_all
-- name    : IdentifyControl.VCG.claim_4_5_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:47:47.671919+00:00
-- url     : https://prove2.me/theorems/efbc2028-c4d1-54aa-acd7-6c3c70ac73e2
-- title:
--   Claim 4.5 for every $\ell$: identifying sets for the vertex-cover gadget can avoid $E'$
-- statement:
--   Claim 4.5 of the source, for every number $\ell$ of copies.
--
--   Let $\bar G = (\bar V, \bar E)$ be a loopless undirected graph, let $\ell \in \mathbb N$, and let $G = (V, E)$ be the vertex-cover gadget digraph of the proof of Theorem 4.4. It has nodes $s, t$, $u_e$ for $e \in \bar E$, and $v_i$ for $v \in \bar V$, $i \in [\ell]$, and arcs $E_s = \{(s,u_e)\}$, $E' = \{(u_e, v_i) : v \in e\}$ and $E_i = \{(v_i, t)\}$. Let $X^{\mathrm{path}}_{G,s,t}$ be the set of incidence vectors of the $s$-$t$-paths of $G$.
--
--   If $S \subseteq E$ is identifying for $X^{\mathrm{path}}_{G,s,t}$, then there is a set $S' \subseteq E$ such that
--
--   1. $|S'| \le |S|$,
--   2. $S'$ is identifying for $X^{\mathrm{path}}_{G,s,t}$,
--   3. $S' \cap E' = \emptyset$, and
--   4. for every $i \in [\ell]$ the set
--   $$
--   U_i = \{v \in \bar V : (v_i, t) \in S'\}
--   $$
--   is a vertex cover of $\bar G$.
--
--   The source states the claim for the $\ell$ of its construction. The published [claim_4_5](p2m:theorem/194c9eb6-0882-5ddc-a285-8cd63e6fa85c) requires $\ell \ge 2$, because the exchange in the source's third case replaces $2\ell$ arcs by $\ell + 2$. This version has no restriction on $\ell$.
--
--   **Formalization Note** The graph $\bar G$ is given by `ends : Fin q → Fin p × Fin p` with distinct ends (parallel edges allowed). The algorithmic part of the claim (constructing $S'$ in polynomial time) is omitted, as in `claim_4_5`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, Claim 4.5, p. 11 (PDF 12); proof in Appendix A, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

set_option autoImplicit false

namespace IdentifyControl.VCG

theorem claim_4_5_all {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset (Arc p q l))
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧
      IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S' ∧ AvoidsE' S' ∧
      ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S' := by sorry

end IdentifyControl.VCG
