-- Prove2me | Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
-- name    : SPGT.S58.crst_5_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:39.92113+00:00
-- url     : https://prove2.me/theorems/ddabbca1-4772-5f9e-a8ac-112636b29a7a
-- title:
--   CRST 5.8: connected sets of minor vertices attaching to an appearance
-- statement:
--   Let $G$ be Berge, $J$ 3-connected, and $L(H)$ an appearance of $J$ in $G$. For $v\in V(J)$ let $N_v=\delta_H(v)$ (a clique of $L(H)$), for a vertex $c$ of $H$ let $N_c=\delta_H(c)$, and for $uv\in E(J)$ let $R_{uv}$ be the path of $L(H)$ formed by the edges of the branch between $u$ and $v$. Let $F\subseteq V(G)\setminus V(L(H))$ be connected, such that the set of attachments of $F$ in $L(H)$ is not local (not contained in some $N_v$ nor in the edge set of some branch), and no member of $F$ is major (its neighbours do not saturate $L(H)$). Then there is a path $P$ of $G$ with $V(P)\subseteq F$ and ends $p_1,p_2$ such that either
--
--   1. there are vertices $c_1,c_2$ of $H$, not in the same branch, such that $p_i$ is complete to $N_{c_i}$ ($i=1,2$) and there are no other edges between $V(P)$ and $V(L(H))$; or
--   2. there is an edge $b_1b_2$ of $J$ such that, writing $r_i$ for the unique vertex of $N_{b_i}\cap V(R_{b_1b_2})$, one of the following holds:
--      - (a) $p_1$ is adjacent to all of $N_{b_1}\setminus\{r_1\}$, $p_2$ has a neighbour in $V(R_{b_1b_2})\setminus\{r_1\}$, and every edge from $V(P)$ to $V(L(H))\setminus\{r_1\}$ is from $p_1$ to $N_{b_1}\setminus\{r_1\}$ or from $p_2$ to $V(R_{b_1b_2})\setminus\{r_1\}$;
--      - (b) $p_i$ is adjacent to all of $N_{b_i}\setminus\{r_i\}$ ($i=1,2$), there are no other edges between $V(P)$ and $V(L(H))$ except possibly $p_1r_1,p_2r_2$, and $P$ has the same parity as $R_{b_1b_2}$;
--      - (c) $p_1=p_2$, $p_1$ is adjacent to all of $(N_{b_1}\cup N_{b_2})\setminus\{r_1,r_2\}$, all its neighbours in $V(L(H))$ lie in $N_{b_1}\cup N_{b_2}\cup V(R_{b_1b_2})$, and $R_{b_1b_2}$ is even;
--      - (d) $r_1=r_2$, $p_i$ is adjacent to all of $N_{b_i}\setminus\{r_i\}$ ($i=1,2$), there are no other edges between $V(P)$ and $V(L(H))\setminus\{r_1\}$, and $P$ is even.
--
--   This is the key lemma of CRST §5 on small attachments.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$. Vertices of $H$ are encoded as branch vertices `inl w` or internal vertices `inr (u,v,k)` of the branch $B_{uv}$; parities of paths are expressed through their numbers of vertices.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 81-82, Theorem 5.8

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_8 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (F : Set V)
    (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)))
    (hnm : ∀ f ∈ F, ¬ IsMajor J G (appS R) (appN J R) f) :
    ∃ P : List V, IsInducedPath G P ∧ (∀ z ∈ P, z ∈ F) ∧ ∃ p₁ p₂ : V,
      P.head? = some p₁ ∧ P.getLast? = some p₂ ∧
      ((∃ c₁ c₂, IsHVertex J R c₁ ∧ IsHVertex J R c₂ ∧
          ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b) ∧
          (∀ x ∈ HDelta J R c₁, G.Adj p₁ x) ∧ (∀ x ∈ HDelta J R c₂, G.Adj p₂ x) ∧
          ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
            (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) ∨
       (∃ b₁ b₂ r₁ r₂, J.Adj b₁ b₂ ∧ (R b₁ b₂).head? = some r₁ ∧ (R b₁ b₂).getLast? = some r₂ ∧
          (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1))))) := by sorry

end SPGT.S58
