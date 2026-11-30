-- Prove2me | Theorems.hex_e0.hex_38.Thm_SPGT_S58_crst_7_5_case2_complete
-- name    : SPGT.S58.crst_7_5_case2_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:41.603196+00:00
-- url     : https://prove2.me/theorems/e03801ba-af81-5d20-ac29-94ae4aa69f58
-- title:
--   CRST 7.5, claim (2): in case 2 every vertex of $N_{c_2}\setminus\{r_2\}$ is $Y$-complete
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph, and $L(H)$ an appearance of $J$ in $G$: for each edge $uv$ of $J$ the branch $B_{uv}$ of $H$ gives an induced path $R_{uv}=L(B_{uv})$ of $G$ (the *rung*), and for each vertex $v$ of $J$ the clique $N_v=\delta_H(v)$ consists of the first vertices of the rungs at $v$. Let $c_1c_2$ be an edge of $J$ whose rung $R_{c_1c_2}$ (from $r_1\in N_{c_1}$ to $r_2\in N_{c_2}$) has an odd number $\ge3$ of vertices, and let $Y$ be an anticonnected set of $B_{c_1c_2}$-dominant vertices. Let $P$ be an induced path of $G$ with distinct ends $p_1,p_2$, disjoint from $V(L(H))\cup Y$, with no $Y$-complete vertex, such that $p_i$ is adjacent to every vertex of $N_{c_i}\setminus\{r_i\}$ ($i=1,2$) and every edge between $V(P)$ and $V(L(H))$ is from $p_i$ to $N_{c_i}$. If every vertex of $N_{c_1}\setminus\{r_1\}$ is $Y$-complete, then every vertex of $N_{c_2}\setminus\{r_2\}$ is $Y$-complete.
--
--   In the proof of 7.5 this is the claim, in case 2 of 5.8.2 with $b_i=c_i$, that $Y$ stays a family of dominant vertices after $R_{c_1c_2}$ is replaced by $P$; the argument uses a prism from 7.1, the linkage lemma 2.8 and 2.2.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, proof of 7.5, claim (2), pp. 95–97 ("We claim also that every vertex of $N_{c_2}\setminus\{r_2\}$ is in $X$", pp. 96–97)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem crst_7_5_case2_complete {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (r₁ r₂ : V) (hr₁ : (R c₁ c₂).head? = some r₁) (hr₂ : (R c₁ c₂).getLast? = some r₂)
    (Y : Set V) (hY : IsConnectedSet Gᶜ Y) (hdom : ∀ y ∈ Y, IsDominant J G R c₁ c₂ y)
    (P : List V) (hP : IsInducedPath G P) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂) (hp : p₁ ≠ p₂)
    (hPd : ∀ z ∈ P, z ∉ appVerts J R) (hPY : ∀ z ∈ P, z ∉ Y)
    (hPX : ∀ z ∈ P, ¬ IsCompleteTo G z Y)
    (hp₁ : ∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x)
    (hp₂ : ∀ x ∈ appN J R c₂, x ≠ r₂ → G.Adj p₂ x)
    (hPe : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ appN J R c₂))
    (hN₁ : ∀ x ∈ appN J R c₁, x ≠ r₁ → IsCompleteTo G x Y) :
    ∀ x ∈ appN J R c₂, x ≠ r₂ → IsCompleteTo G x Y := by sorry

end SPGT.S58
