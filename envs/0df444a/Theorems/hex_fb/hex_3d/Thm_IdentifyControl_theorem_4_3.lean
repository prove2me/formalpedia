-- Prove2me | Theorems.hex_fb.hex_3d.Thm_IdentifyControl_theorem_4_3
-- name    : IdentifyControl.theorem_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:09.273549+00:00
-- url     : https://prove2.me/theorems/fb3d27ca-7537-5e04-bcee-0a49193ffe58
-- title:
--   Theorem 4.3 — polynomial-time test whether $S$ identifies the $s$-$t$-paths of a DAG
-- statement:
--   There is a polynomial algorithm that, given a DAG $G=(V,E)$, two vertices $s,t\in V$ and a set $S\subseteq E$, decides whether $S$ is identifying for $X^{\mathrm{path}}_{G,s,t}$.
--
--   Formally: some language in P contains the code of every DAG instance $(G,s,t,S)$ with $S$ identifying and the code of no DAG instance with $S$ not identifying.
--
--   Differences from the source:
--   - encoding: a polynomial algorithm deciding the question on DAG inputs → a Turing machine of the published CookPvsNP model (polynomial-time computable map or language in P) on binary instance codes over Fin 3 (IdentifyControl.Encoding); reason: the standard model for discrete inputs; the codes are polynomially equivalent to adjacency-list codes
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.3, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.3** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.3, p. 10 (PDF 11)). There is
a polynomial algorithm that, given a DAG `G = (V, E)`, two vertices `s, t ∈ V` and a set `S ⊆ E`,
decides whether `S` is identifying for `X^path_{G,s,t}`.

**Formalization Note** Algorithms on discrete inputs are Turing machines of the published
`CookPvsNP` model running on instance codes (`IdTestInst.enc`, `Def_IdentifyControl_Encoding`).
"Decides, given a DAG" is a promise: some language `L ∈ P` contains the code of every DAG instance
`(G, s, t, S)` with `S` identifying and no code of a DAG instance with `S` not identifying;
codes of other words are unconstrained. -/
theorem theorem_4_3 :
    ∃ L ∈ CookPvsNP.P Sym, ∀ I : IdTestInst, I.G.toDigraph.IsDAG →
      (I.enc ∈ L ↔ IsIdentifying (I.G.toDigraph.Xpath I.s I.t) I.S) := by sorry

end IdentifyControl
