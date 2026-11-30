-- Prove2me | Theorems.hex_e3.hex_e8.Thm_SPGT_S58_lemma_6_1_compl_K4
-- name    : SPGT.S58.lemma_6_1_compl_K4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:36.179132+00:00
-- url     : https://prove2.me/theorems/e3e8ed8d-fad8-52b7-8d00-1e0e686e1043
-- title:
--   A nondegenerate $K_4$ appearance in the complement (corrected CRST 6.1)
-- statement:
--   Let $G$ be a graph and $Q=y_1\cdots y_2$ an induced path of $\overline G$ with an odd number $\ge 3$ of vertices. Let $e_1,d_2,e_2,d_1,f_1,f_2,e_3$ be vertices not in $Q$ such that
--
--   1. $e_1,d_2$ are adjacent in $G$ to every vertex of $Q$ except $y_1$, and nonadjacent to $y_1$;
--   2. $e_2,d_1$ are adjacent in $G$ to every vertex of $Q$ except $y_2$, and nonadjacent to $y_2$;
--   3. $f_1,f_2,e_3$ are adjacent in $G$ to every vertex of $Q$;
--   4. $e_1\ne d_2$, $e_2\ne d_1$, $f_1\ne e_3$, $f_2\ne e_3$;
--   5. the adjacent pairs among them in $G$ are exactly those of the line graph of the configuration in which $e_1=bb_1$, $e_2=bb_2$, $e_3=bb_3'$, $d_1=vb_1$, $d_2=vb_2$, $f_1=ub_1$, $f_2=ub_2$ (edges of $H$ sharing an end): $e_1d_1, e_1e_2, e_1f_1, e_1e_3, f_2d_2, f_2e_2, f_2f_1, d_2d_1, d_2e_2, d_1f_1, e_2e_3$ are edges and the other ten pairs are non-edges.
--
--   Then $K_4$ has a nondegenerate appearance in $\overline G$: the paths $Q$, $e_1$-$f_2$, $d_2$, $d_1$, $e_2$-$f_1$, $e_3$ of $\overline G$ form the line graph of a bipartite subdivision of $K_4$ with branch-vertex cliques $\{y_1,e_1,d_2\}$, $\{y_2,e_2,d_1\}$, $\{f_2,d_1,e_3\}$, $\{f_1,d_2,e_3\}$.
--
--   This replaces the unjustified "overshadowed appearance in $G$" conclusion in claim (12) of the proof of CRST 6.1 (even case); see the mission discussion on the counterexample to 6.1/8.6.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 90-91, proof of 6.1, claim (12) (corrected conclusion)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_compl_K4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (hodd : Odd Q.length)
    (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V)
    (hX₁ : ∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y)
    (hX₂ : ∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y)
    (hX : ∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)
    (hne : e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃)
    (hadj : G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
      G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃)
    (hnon : ¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
      ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃) :
    AppearsK4Nondegenerate Gᶜ := by sorry

end SPGT.S58
