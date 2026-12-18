-- Prove2me | Theorems.hex_ee.hex_70.Thm_IdentifyControl_corollary_4_7
-- name    : IdentifyControl.corollary_4_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:21.435747+00:00
-- url     : https://prove2.me/theorems/ee706b8b-ee33-56c8-84ff-b3416834985a
-- title:
--   Corollary 4.7 — a $\sqrt{|E|}$-approximation for minimum identifying sets of $s$-$t$-paths in a DAG
-- statement:
--   There is a polynomial-time $\sqrt{|E|}$-approximation for computing a minimum-size identifying set for $X^{\mathrm{path}}_{G,s,t}$ when $G$ is a DAG: on every DAG instance $(G,s,t)$ it outputs an identifying set $S$ with $|S|\le\sqrt{|E|}\cdot|S'|$ for every identifying set $S'$.
--
--   Differences from the source:
--   - encoding: an α-approximation algorithm (polynomial time, feasible output of size at most α·OPT) → a Turing machine of the published CookPvsNP model (polynomial-time computable map or language in P) on binary instance codes over Fin 3 (IdentifyControl.Encoding); reason: the standard model for discrete inputs; the codes are polynomially equivalent to adjacency-list codes
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 4.7, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 4.7** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 4.7, p. 12 (PDF 13)). There
is a `√|E|`-approximation for computing a minimum-size identifying set for `X^path_{G,s,t}` when `G`
is a DAG.

**Formalization Note** A `√|E|`-approximation is a polynomial-time computable map
(`CookPvsNP.PolyTimeComputable`) from instance codes `(G, s, t)` (`STInst.enc`) to arc-set codes
(`encSet`) whose output on every DAG instance is an identifying set `S` with
`|S| ≤ √|E| · |S'|` for every identifying set `S'` (equivalently `≤ √|E| · OPT`). -/
theorem corollary_4_7 :
    ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : STInst, I.G.toDigraph.IsDAG →
        ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
          ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
            (S.card : ℝ) ≤ Real.sqrt I.G.arcs.length * S'.card := by sorry

end IdentifyControl
