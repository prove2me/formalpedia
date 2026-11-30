-- Prove2me | Theorems.hex_f1.hex_e0.Thm_SPGT_S10_lemma_10_2
-- name    : SPGT.S10.lemma_10_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:35.987646+00:00
-- url     : https://prove2.me/theorems/f1e0f45f-fceb-5239-be8a-8520bb3815b3
-- title:
--   CRST 10.2: a prism with a short-rung bridge gives a nondegenerate $K_4$ appearance
-- statement:
--   Let $G$ be a Berge graph and let $R_1,R_2,R_3$ be paths $a_i\text{-}R_i\text{-}b_i$ forming a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ (each $R_i$ is an induced path with ends $a_i,b_i$, the paths are disjoint, and the only edges between $V(R_i)$ and $V(R_j)$ for $i\neq j$ are $a_ia_j$ and $b_ib_j$). A set $X$ *saturates* $K$ if it contains at least two vertices of each triangle; a vertex is *major* if its neighbour set saturates $K$. A subset of $V(K)$ is *local* if it lies inside some $V(R_i)$ or inside one of the triangles. For $F\subseteq V(G)\setminus V(K)$, an *attachment* of $F$ is a vertex of $K$ with a neighbour in $F$.
--
--   Let $f_1\text{-}\cdots\text{-}f_n$ be an induced path in $V(G)\setminus V(K)$ containing no major vertex, such that $f_1$ has exactly the two adjacent neighbours $R_i[t],R_i[t+1]$ in $V(K)$, $f_n$ has exactly the two adjacent neighbours $R_j[s],R_j[s+1]$ in $V(K)$ ($i\neq j$), and there are no other edges between the path and $V(K)$ (outcome 1 of 10.1). Then either both $R_i$ and $R_j$ have length $1$, or there is a nondegenerate appearance of $K_4$ in $G$.
--
--   The graph induced on the prism together with the path is the line graph of a bipartite subdivision of $K_4$; this lemma says it is nondegenerate unless the two bridged rungs are single edges.
--
--   **Formalization Note** The prism is given as `R : Fin 3 → List V` (`IsPrism` from `SPGT_Core`), with `a i`, `b i` the first and last vertices of `R i`; path lengths are counted in edges, i.e. `(R i).length - 1`. Vocabulary (`IsMajor`, `Saturates`, `IsLocal`, `attach`, `Out1`–`Out4`) is in the definition `SPGT_S10`.
-- source:
--   M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 10, statement 10.2, p. 121

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem lemma_10_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (f : List V) (hf : IsInducedPath G f) (hfK : ∀ v ∈ f, v ∉ pverts R)
    (hmaj : ∀ v ∈ f, ¬ IsMajor G a b v) (i j : Fin 3) (t s : ℕ) (h1 : Out1At G R i j t s f) :
    ((R i).length = 2 ∧ (R j).length = 2) ∨ AppearsK4Nondegenerate G := by sorry

end SPGT.S10
