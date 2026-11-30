-- Prove2me | Theorems.hex_e3.hex_23.Thm_SPGT_S58_rung_replace_crst
-- name    : SPGT.S58.rung_replace_crst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:36:20.736159+00:00
-- url     : https://prove2.me/theorems/e32355d9-46a6-5bc7-ba2c-469771249dec
-- title:
--   CRST 7.5: replacing a rung using an outcome of 5.8.2
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph, and $L(H)$ an appearance of $J$ in $G$: for each edge $uv$ of $J$ the branch $B_{uv}$ of $H$ gives an induced path $R_{uv}=L(B_{uv})$ of $G$ (the *rung*), and for each vertex $v$ of $J$ the clique $N_v=\delta_H(v)$ consists of the first vertices of the rungs at $v$. Let $P$ be an induced path of $G$ with ends $p_1,p_2$ and no vertex in $V(L(H))$, let $b_1b_2$ be an edge of $J$, and let $r_1,r_2$ be the first and last vertices of $R_{b_1b_2}$ (so $r_i\in N_{b_i}$). Suppose one of the four outcomes of 5.8.2 holds:
--
--   1. $p_1$ is adjacent to every vertex of $N_{b_1}\setminus\{r_1\}$, $p_2$ has a neighbour in $R_{b_1b_2}\setminus r_1$, and every edge between $V(P)$ and $V(L(H))\setminus\{r_1\}$ is from $p_1$ to $N_{b_1}$ or from $p_2$ to $R_{b_1b_2}$;
--   2. $p_i$ is adjacent to every vertex of $N_{b_i}\setminus\{r_i\}$ ($i=1,2$), every edge between $V(P)$ and $V(L(H))$ is from $p_i$ to $N_{b_i}$, and $P$ and $R_{b_1b_2}$ have the same parity;
--   3. $p_1=p_2$ is adjacent to every vertex of $(N_{b_1}\cup N_{b_2})\setminus\{r_1,r_2\}$, all its neighbours in $V(L(H))$ lie in $N_{b_1}\cup N_{b_2}\cup V(R_{b_1b_2})$, and $R_{b_1b_2}$ has even length;
--   4. $r_1=r_2$, $p_i$ is adjacent to every vertex of $N_{b_i}\setminus\{r_i\}$, every edge between $V(P)$ and $V(L(H))\setminus\{r_1\}$ is from $p_i$ to $N_{b_i}$, and $P$ has even length.
--
--   Let $R'$ be the unique induced path from $p_1$ to $r_2$ in $G|((V(P)\cup V(R_{b_1b_2}))\setminus\{r_1\})$ in case 1, and $R'=P$ otherwise. Then replacing $R_{b_1b_2}$ by $R'$ gives another appearance $L(H')$ of $J$ in $G$ (all other rungs unchanged); $R'$ starts at $p_1$, contains $V(P)$, and is contained in $V(P)\cup (V(R_{b_1b_2})\setminus\{r_1\})$; $R'$ has the same parity as $R_{b_1b_2}$ (the parity condition of an appearance), in case 1 it ends at $r_2$, and if case 1 does not hold then $R'=P$.
--
--   This is the rung-replacement step of the proof of 7.5 (and the reason for the name of §7).
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, proof of 7.5, claim (2), pp. 95–97 ("In case 1, let $R'$ be the (unique) path from $p_1$ to $s_2$ ... we obtain another appearance of $J$ in $G$", p. 96)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem rung_replace_crst {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R : W → W → List V) (hR : IsAppearance J G R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (b₁ b₂ : W) (r₁ r₂ : V) (hb : J.Adj b₁ b₂) (hr₁ : (R b₁ b₂).head? = some r₁)
    (hr₂ : (R b₁ b₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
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
              Even (P.length - 1))) :
    ∃ R' : W → W → List V, IsAppearance J G R' ∧
      (∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R' u v = R u v) ∧
      (R' b₁ b₂).head? = some p₁ ∧ (∀ z ∈ P, z ∈ R' b₁ b₂) ∧
      (R' b₁ b₂).length % 2 = (R b₁ b₂).length % 2 ∧
      (∀ z ∈ R' b₁ b₂, z ∈ P ∨ (z ∈ R b₁ b₂ ∧ z ≠ r₁)) ∧
      (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        (R' b₁ b₂).getLast? = some r₂) ∧
      (¬ ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧ (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) →
        R' b₁ b₂ = P) := by sorry

end SPGT.S58
