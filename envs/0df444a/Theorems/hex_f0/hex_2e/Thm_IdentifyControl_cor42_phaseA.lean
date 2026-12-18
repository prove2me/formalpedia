-- Prove2me | Theorems.hex_f0.hex_2e.Thm_IdentifyControl_cor42_phaseA
-- name    : IdentifyControl.cor42_phaseA
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:45:02.05066+00:00
-- url     : https://prove2.me/theorems/f02eb7a9-1231-573b-b460-1f8b563cb51f
-- title:
--   Corollary 4.2, phase A: reachability and the arc set $E'$
-- statement:
--   **Phase A of the algorithm of Corollary 4.2.** Let $G = (V, E)$ be a digraph given as a `DigraphInst` with $n$ nodes and $m$ arcs, let $s, t \in V$ and let $w \in \mathbb{R}^E$. Run the compiled program $P_{42}$ (`Def_IdentifyControl_Cor42Program`) on the input `graphInput G s t w` with the empty oracle. Write $a \rightsquigarrow b$ when node $b$ is reachable from node $a$ in $G$ (reflexive–transitive closure of the arc relation). Then after some number $T$ of steps,
--
--   1. the program counter is at the start of phase B, i.e. at address $\mathrm{size}(\mathrm{progA})$, and
--   $$T \le 40(m+n) + 200 + (4n^2 + 5n + 10) + \bigl(n(m(9n+14)+8)+3\bigr) + \bigl(m(4n+26)+4n+12\bigr);$$
--   2. the memory $(R, N)$ at that moment has the layout $\mathrm{Lay}$ with base address $A = 64(m+n)$: the constants, the sizes, $s$, $t$, the weights $w_e$ and the tails and heads of all arcs sit at their fixed addresses;
--   3. for every arc $e$, the flag $N[\mathrm{DBa} + e]$ is positive if and only if
--   $$s \rightsquigarrow t \quad\text{and}\quad \bigl( (s \rightsquigarrow \mathrm{tail}(e) \text{ and } \mathrm{head}(e) \rightsquigarrow t) \text{ or } \mathrm{head}(e) \rightsquigarrow \mathrm{tail}(e) \bigr).$$
--
--   The arcs flagged in item 3 form the set $E'$ of arcs that lie on an $s$–$t$ path or on a directed cycle (when an $s$–$t$ path exists). Phase A therefore computes the ground set of the matroid of Theorem 4.1 within $O((n+m)^3)$ steps. Together with [phase B](p2m:theorem/233a37be-b9da-525f-bea8-50667884e8d8) this gives the algorithm of Corollary 4.2.
--
--   **Formalization Note** The statement is about iterating the platform's `step` function, so it is independent of the internal structured-program semantics used in its proof.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 4.1 and the discussion before Corollary 4.2, pp. 9-10 (PDF 10-11); Corollary 4.2, p. 10. Phase A of the algorithm described there.

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs
import Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program

set_option autoImplicit false

namespace IdentifyControl

theorem cor42_phaseA (G : DigraphInst) (s t : Fin G.n) (w : Fin G.arcs.length → ℝ) :
    ∃ (T : ℕ) (u : ICRAM.Mem),
      (step IC42P.P42 noOracle)^[T] (initState (graphInput G s t w).1 (graphInput G s t w).2) =
        ⟨IC42P.progA.size, u.R, u.N⟩ ∧
      T ≤ (40 * (G.arcs.length + G.n) + 200) + (4 * (G.n * G.n) + 5 * G.n + 10) +
        (G.n * (G.arcs.length * (9 * G.n + 14) + 8) + 3) +
        (G.arcs.length * (4 * G.n + 26) + 4 * G.n + 12) ∧
      IC42P.Lay G.n G.arcs.length (64 * (G.arcs.length + G.n)) s.val t.val
        (fun e => (graphInput G s t w).1.getD (4 + e) 0)
        (fun e => (graphInput G s t w).1.getD (4 + G.arcs.length + e) 0)
        (fun e => (graphInput G s t w).2.getD e 0) u ∧
      ∀ e : Fin G.arcs.length,
        0 < u.N (IC42P.DBa G.n G.arcs.length (64 * (G.arcs.length + G.n)) + e.val) ↔
          (Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
              s t ∧
            ((Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                s (G.toDigraph.tail e) ∧
              Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) t) ∨
             Relation.ReflTransGen (fun a b => ∃ f, G.toDigraph.tail f = a ∧ G.toDigraph.head f = b)
                (G.toDigraph.head e) (G.toDigraph.tail e))) := by sorry

end IdentifyControl
