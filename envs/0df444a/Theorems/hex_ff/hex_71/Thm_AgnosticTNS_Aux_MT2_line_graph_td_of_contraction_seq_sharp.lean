-- Prove2me | Theorems.hex_ff.hex_71.Thm_AgnosticTNS_Aux_MT2_line_graph_td_of_contraction_seq_sharp
-- name    : AgnosticTNS.Aux.MT2.line_graph_td_of_contraction_seq_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:57.636128+00:00
-- url     : https://prove2.me/theorems/ff71285f-8185-5ef5-860a-33c30b57869d
-- title:
--   Sharpened Lemma 5.11: $\mathrm{tw}(L(G))\le\max\{2\,\mathrm{cc}(G)-1,0\}$ via a contraction-sequence tree decomposition
-- statement:
--   This sharpens the second inequality of (5.26) in Lemma 5.11 of Caro–McHugh–Strelchuk. The paper proves $\operatorname{tw}(L(G))\le 2\operatorname{cc}(G)$; we show $\operatorname{tw}(L(G))\le\max\{2\operatorname{cc}(G)-1,\,0\}$.
--
--   Let $G=([n],E)$ be a connected simple graph and $L(G)$ its line graph. Let $\sigma$ be a contraction sequence of $G$ (Definition 5.4) of complexity $C$. Then $L(G)$ has a tree decomposition whose bags have at most $\max\{2C,1\}$ elements. Concretely, there are a finite tree $\mathcal T$ and bags $B_s\subseteq E$ such that:
--
--   1. every edge of $G$ lies in some bag;
--   2. any two edges of $G$ sharing an endpoint lie together in some bag;
--   3. for every edge $e$, the nodes whose bags contain $e$ induce a connected subtree of $\mathcal T$;
--   4. $|B_s|\le\max\{2C,1\}$ for every node $s$.
--
--   Hence
--   $$
--   \operatorname{tw}(L(G))\le\max\{2C-1,\,0\},
--   $$
--   and minimising over $\sigma$ gives $\operatorname{tw}(L(G))\le\max\{2\operatorname{cc}(G)-1,0\}$.
--
--   The improvement comes from the count (5.28). A merge of two original vertices has $m=1$ joining edge, so its bag has at most $C+1\le 2C$ elements when $C\ge1$. Any other merge has $m\le C$, giving at most $2C$.
--
--   **Formalization Note** Same setting as `AgnosticTNS.Aux.MT.line_graph_td_of_contraction_seq`: contraction sequences and complexity are `AgnosticTNS.Supplement.IsContractionSeq` and `contrComplexity`; edges are elements of `Sym2 (Fin n)` in `G.edgeFinset`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, second inequality of (5.26) (tw(L(G)) ≤ 2cc(G)) and its proof, Eq. (5.28), pp.44-45; Markov–Shi [MS08, Proposition 4.2]; strengthening (bags ≤ max(2C,1))

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.MT2

theorem line_graph_td_of_contraction_seq_sharp {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ max (2 * contrComplexity G steps) 1) := by sorry

end AgnosticTNS.Aux.MT2
