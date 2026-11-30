-- Prove2me | Theorems.hex_df.hex_67.Thm_SPGT_S13_lemma_12_2
-- name    : SPGT.S13.lemma_12_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:00.431779+00:00
-- url     : https://prove2.me/theorems/df6718c3-f679-5566-8877-66627b17f49e
-- title:
--   CRST 12.2: connected sets with nonlocal attachments to a maximal staircase
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism and no 1-breaker. Let $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ be a maximal staircase in $G$, and let $F\subseteq V(G)\setminus V(K)$ be connected, such that its set of attachments in $V(K)$ is not local with respect to $K$ (that is, not contained in any of $V(S)$, $V(R_0)$, $A\cup\{a_0\}$, $B\cup\{b_0\}$). Then $F$ contains one of:
--
--   1. a major vertex (a vertex with neighbours in all of $A$, $B$ and $V(R_0)$);
--   2. a banister $u\text{-}R\text{-}v$ such that there are no edges between $V(R)$ and $V(R_0)$;
--   3. a path $u\text{-}R\text{-}v$ where $u$ is a left-star, $v$ has a neighbour in $R_0\setminus a_0$, and there are no edges between $V(R\setminus u)$ and $V(S)$; or the same with left and right exchanged ($u$ a right-star and $v$ with a neighbour in $R_0\setminus b_0$).
--
--   This is the analogue for connected sets of the vertex classification 12.1.
--
--   **Formalization Note.** Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 12, 12.2, p. 136

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker

namespace SPGT.S13

open StrongPerfectGraph.OddPrism

theorem lemma_12_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (a₀ b₀ : V)
    (hK : IsMaximalStaircase G A C B r)
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (F : Set V) (hF : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ f ∉ r)
    (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hloc : ¬ IsLocalStaircase A C B r a₀ b₀
      {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ ∃ f ∈ F, G.Adj f x}) :
    (∃ v ∈ F, IsMajor G A C B r v) ∨
    (∃ R : List V, IsBanister G A C B R ∧ (∀ x ∈ R, x ∈ F) ∧ ∀ x ∈ R, ∀ y ∈ r, ¬ G.Adj x y) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsLeftStar G A C B u ∧ (∃ y ∈ r, y ≠ a₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsRightStar G A C B u ∧ (∃ y ∈ r, y ≠ b₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) := by sorry

end SPGT.S13
