-- Prove2me | Theorems.hex_e1.hex_b3.Thm_SPGT_S13F_claim_12_4_5
-- name    : SPGT.S13F.claim_12_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:49:10.497548+00:00
-- url     : https://prove2.me/theorems/e1b39d66-5a30-415e-afb3-587a5b2c2deb
-- title:
--   CRST 12.4, claim (5): separation by $Q$ and the $Q$-complete vertices
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism and no 1-breaker. Let $(K,Q)$ be a 2-breaker in $G$, where $K=(S,\,a_0\text{-}R_0\text{-}b_0)$ is a strongly maximal staircase with strip $S=(A,C,B)$ and banister $R_0$ from $a_0$ to $b_0$, and $Q\subseteq V(G)\setminus V(K)$ is anticonnected; some vertex of $A$, some vertex of $B$ and some vertex of $R_0$ are $Q$-complete, while $a_0,b_0$ are not. Assume moreover that $Q$ is maximal for $K$ (as in claim (3)). Then every path (equivalently, every walk) of $G$ from an $A$-complete vertex to a vertex with a neighbour in $B\cup C$ contains a vertex of $Q$ or a $Q$-complete vertex.
--
--   This is claim (5) in the proof of 12.4 of CRST; together with claim (2) it yields a loose skew partition $(V(G)\setminus(Q\cup X),\,Q\cup X)$, where $X$ is the set of $Q$-complete vertices.
--
--   **Formalization Note** The path is given as a list whose consecutive entries are adjacent (a walk).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 12, proof of 12.4, pp. 140-142, claim (5)

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes

open StrongPerfectGraph.OddPrism

namespace SPGT.S13F

theorem claim_12_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q)
    (hmax : ∀ Q' : Set V, IsTwoBreaker G A C B r Q' → Q ⊆ Q' → Q' ⊆ Q) :
    ∀ P : List V, P.IsChain G.Adj → ∀ x y : V, P.head? = some x → P.getLast? = some y →
      (∀ a ∈ A, G.Adj x a) → (∃ s ∈ B ∪ C, G.Adj y s) →
      ∃ z ∈ P, z ∈ Q ∨ ∀ q ∈ Q, G.Adj z q := by sorry

end SPGT.S13F
