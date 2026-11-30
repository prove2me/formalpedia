-- Prove2me | Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement
-- name    : SPGT.S58.outcome1_enlargement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:40:20.45528+00:00
-- url     : https://prove2.me/theorems/f3228b99-275b-56df-b94e-d1a1ad0a4c81
-- title:
--   Outcome 5.8.1 yields a nondegenerate appearance of a J-enlargement
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $L(H)$ an appearance of $J$ in $G$, nondegenerate if $J=K_4$; for a vertex $c$ of $H$ write $\delta_H(c)$ for the set of edges of $H$ at $c$, viewed as a clique of $L(H)$. Let $P$ be an induced path of $G$ disjoint from $V(L(H))$, with ends $p_1,p_2$ (possibly $p_1=p_2$). Suppose there are vertices $c_1,c_2$ of $H$, not in a common branch of $H$, such that $p_i$ is complete to $\delta_H(c_i)$ for $i=1,2$, and there are no other edges between $V(P)$ and $V(L(H))$ (outcome 5.8.1 of CRST 5.8).
--
--   Then some $J$-enlargement has a nondegenerate appearance in $G$.
--
--   Indeed, $G[V(L(H))\cup V(P)]$ is the line graph of $H'$, obtained from $H$ by adding a path from $c_1$ to $c_2$ whose edges are the vertices of $P$; $H'$ is a bipartite subdivision of a $J$-enlargement $J'$, and the appearance is nondegenerate. This step is used in claims (2) and (3) of CRST 8.5.
--
--   **Formalization Note** Vertices of $H$ are encoded as branch vertices $w\in V(J)$ or internal positions $(u,v,k)$ of the branch $B_{uv}$; $\delta_H(c)$ is `HDelta`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 102, proof of 8.5 claim (2) ("Suppose that 5.8.1 holds. Then there is an appearance L(H') ... nondegenerate"), with statement 5.8.1 on p. 81

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem outcome1_enlargement {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hnd : IsK4Graph J → ¬ IsDegenerateApp J R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) :
    EnlargementAppearsNondeg J G := by sorry

end SPGT.S58
