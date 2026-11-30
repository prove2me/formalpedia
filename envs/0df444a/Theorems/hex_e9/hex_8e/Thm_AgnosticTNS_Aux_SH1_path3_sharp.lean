-- Prove2me | Theorems.hex_e9.hex_8e.Thm_AgnosticTNS_Aux_SH1_path3_sharp
-- name    : AgnosticTNS.Aux.SH1.path3_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:56.180884+00:00
-- url     : https://prove2.me/theorems/e98ecf54-1860-5c98-860e-395fbf04f540
-- title:
--   Sharpness for Lemma 5.11: $\mathrm{cc}(P_3)=\mathrm{tw}(L(P_3))=1=2\,\mathrm{cc}(P_3)-1$
-- statement:
--   This is a sharpness example for Lemma 5.11 of Caro–McHugh–Strelchuk.
--
--   The paper proves $\operatorname{cc}(G)\le\operatorname{tw}(L(G))\le2\operatorname{cc}(G)$ for connected simple graphs (Eq. (5.26)). The platform also has the sharper upper bound $\operatorname{tw}(L(G))\le\max\{2\operatorname{cc}(G)-1,0\}$ (`AgnosticTNS.Aux.L511S.lemma_5_11_sharp`).
--
--   For the path $P_3$ on three vertices $0-1-2$, whose line graph is a single edge,
--   $$
--   \operatorname{cc}(P_3)=1,\qquad \operatorname{tw}(L(P_3))=1=2\operatorname{cc}(P_3)-1 .
--   $$
--   So the sharpened bound is attained, and the factor-two bound $2\operatorname{cc}(G)$ of (5.26) is not attained in this case.
--
--   **Formalization Note** $\operatorname{tw}(L(G))$ is written out inline as in `AgnosticTNS.Aux.L511.lemma_5_11`: the least $k$ admitting a tree decomposition of $L(G)$ with bags of size at most $k+1$. $P_3$ is `SimpleGraph.pathGraph 3`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, Eq. (5.26), p.44 — sharpness example

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.SH1

theorem path3_sharp :
    cc (SimpleGraph.pathGraph 3) = 1 ∧ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} = 1 ∧
    sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} = 2 * cc (SimpleGraph.pathGraph 3) - 1 := by sorry

end AgnosticTNS.Aux.SH1
