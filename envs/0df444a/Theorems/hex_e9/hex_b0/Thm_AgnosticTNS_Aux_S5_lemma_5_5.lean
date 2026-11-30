-- Prove2me | Theorems.hex_e9.hex_b0.Thm_AgnosticTNS_Aux_S5_lemma_5_5
-- name    : AgnosticTNS.Aux.S5.lemma_5_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:12:52.113515+00:00
-- url     : https://prove2.me/theorems/e9b01c01-79d0-539b-8f36-ffc8a5ad312c
-- title:
--   Lemma 5.5: from contraction sequences to learning sequences
-- statement:
--   Let $G=(V,E)$ be a connected graph on $n\ge 2$ vertices $V=\{0,\dots,n-1\}$, and let $\mathcal C=(A_1\cup B_1,\dots,A_m\cup B_m)$ be a contraction sequence of $G$ in the sense of Definition 5.4: starting from the partition of $V$ into singletons, step $k$ merges two distinct current parts $A_k,B_k$ joined by an edge of $G$, and at the end every part is closed under reachability. Write
--   $$
--   \mathrm{cc}(\mathcal C)=\max_{k}\,|\mathrm{cut}_G(A_k\cup B_k)|
--   $$
--   for its complexity (the maximal degree of a vertex created by a contraction). Then there is a learning sequence $\mathcal L=(S_i,I_i,F_i)_{i=1}^{L}$ for $G$ such that
--
--   1. $L=n-1$;
--   2. every step has exactly two components: $|I_i|+|F_i|=2$ for all $i$;
--   3. every set $S_i$ has cut size at most the complexity of the contraction sequence:
--   $$
--   |\mathrm{cut}_G(S_i)|\le \mathrm{cc}(\mathcal C)\qquad\text{for all } i\in[L].
--   $$
--
--   The learning sequence is the one read off from the contraction sequence: $S_i=A_i\cup B_i$, the children $I_i$ are the earlier steps that created $A_i$ or $B_i$, and $F_i$ collects those of $A_i,B_i$ that are original vertices. This is Lemma 5.5 of the source (from contraction sequences to learning sequences); with the uniform rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ it gives the learning-complexity bound of Corollary 5.6.
--
--   **Formalization Note** The source states that $\mathcal L$ can be computed in polynomial time from $\mathcal C$; this algorithmic clause is not formalized. Property 2 and the bound on $L$ are the structural facts about the constructed sequence used in Corollary 5.6. A contraction sequence is a list of pairs $(A_k,B_k)$ of vertex sets (definition `IsContractionSeq`).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106, Section 5.2, Lemma 5.5, p.41-42 (Definition 5.4, p.41)

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.S5
theorem lemma_5_5 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2 ≤ n)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ (∀ i, (Ls.I i).card + (Ls.F i).card = 2) ∧
      ∀ i, (cut G (Ls.S i)).card ≤ contrComplexity G steps := by sorry
end AgnosticTNS.Aux.S5
