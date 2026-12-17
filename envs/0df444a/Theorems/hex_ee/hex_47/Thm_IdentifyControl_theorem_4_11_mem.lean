-- Prove2me | Theorems.hex_ee.hex_47.Thm_IdentifyControl_theorem_4_11_mem
-- name    : IdentifyControl.theorem_4_11_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:38.73065+00:00
-- url     : https://prove2.me/theorems/ee47dade-c05f-5876-baa0-3bccdb993b51
-- title:
--   Theorem 4.11 (membership) — small identifying sets for $X^{\mathrm{path}}_{G,s,t}$ are in $\Sigma^p_2$
-- statement:
--   The problem of Theorem 4.11 lies in $\Sigma^p_2$: given a digraph $G = (V, E)$, two nodes $s, t \in V$ and $k \in \mathbb N$, deciding whether there is an identifying set $S$ for
--
--   $$
--   X^{\mathrm{path}}_{G,s,t} = \{\chi_P : P \text{ is an } s\text{-}t\text{-path in } G\}
--   $$
--
--   with $|S| \le k$ is a problem in $\Sigma^p_2$.
--
--   A set $S \subseteq E$ is identifying for $X^{\mathrm{path}}_{G,s,t}$ when any two distinct $s$-$t$-paths $P \ne Q$ differ on some arc of $S$. The problem therefore has the $\exists\forall$ form "there is $S$ with $|S| \le k$ such that for all pairs of $s$-$t$-paths $P, Q$ with $P \cap S = Q \cap S$ we have $P = Q$", where both the set $S$ and the pair $(P, Q)$ are certificates of polynomial size and the inner condition can be checked in polynomial time.
--
--   This is the membership half of Theorem 4.11; the hardness half is proved by the chain of reductions of Appendix C.
--
--   **Formalization Note** The language is the set of codes `BudgetInst.enc` of yes-instances; $\Sigma^p_2$ is the published `BudgetCoreExchange.Sigma2P` on Cook's Turing-machine model `CookPvsNP`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 4.11, p. 15 (PDF 16) (membership in Σᵖ₂)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false

namespace IdentifyControl

theorem theorem_4_11_mem :
    yesLang BudgetInst.enc (fun I : BudgetInst =>
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S) ∈ BudgetCoreExchange.Sigma2P Sym := by sorry

end IdentifyControl
