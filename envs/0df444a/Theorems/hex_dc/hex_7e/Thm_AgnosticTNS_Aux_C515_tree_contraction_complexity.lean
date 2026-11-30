-- Prove2me | Theorems.hex_dc.hex_7e.Thm_AgnosticTNS_Aux_C515_tree_contraction_complexity
-- name    : AgnosticTNS.Aux.C515.tree_contraction_complexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:08.493694+00:00
-- url     : https://prove2.me/theorems/dc7e17ed-703d-5cf3-9aa9-a953b3bbc564
-- title:
--   Trees have contraction complexity at most $\Delta-1$
-- statement:
--   Let $T$ be a tree on the vertex set $[n]$ with $n\ge2$ vertices and maximum degree $\Delta$. Then $T$ has a contraction sequence (Definition 5.4) of complexity at most $\Delta-1$; in particular
--
--   $$
--   \mathrm{cc}(T)\le\Delta-1 .
--   $$
--
--   Recall that a contraction sequence repeatedly merges two current vertices joined by an edge, and its complexity is the largest degree $|\mathrm{cut}_T(A\cup B)|$ of a vertex created by a merge. The sequence is obtained by repeatedly contracting a leaf of the current tree with its unique neighbour: the created vertex has the neighbour's degree minus one, so no degree ever exceeds $\Delta$ and every created vertex has degree at most $\Delta-1$.
--
--   Combined with Corollary 5.10, this gives agnostic learning on trees of maximum degree $\Delta=O(\log n)$ with polynomial copy complexity and running time for fixed $d$ and $\chi$ (Corollary 5.15).
--
--   **Formalization Note** The polynomial-time construction and the learning consequence are not part of this statement. `cc` is an `sInf`, so the first conjunct (an explicit sequence) is what makes the second meaningful.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.15 (Trees of logarithmic degree), proof, p.46

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C515

theorem tree_contraction_complexity {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ n) :
    (∃ steps, IsContractionSeq T steps ∧ contrComplexity T steps ≤ T.maxDegree - 1) ∧
      cc T ≤ T.maxDegree - 1 := by sorry

end AgnosticTNS.Aux.C515
