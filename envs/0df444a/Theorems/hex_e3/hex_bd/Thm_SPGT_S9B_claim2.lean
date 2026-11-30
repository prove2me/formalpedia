-- Prove2me | Theorems.hex_e3.hex_bd.Thm_SPGT_S9B_claim2
-- name    : SPGT.S9B.claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:56.62626+00:00
-- url     : https://prove2.me/theorems/e3bd2b2e-cb8b-55bb-b20c-763f548e1c71
-- title:
--   CRST 9.6, claim (2): both $M$ and $N$ nonempty
-- statement:
--   Let $G$ be a Berge graph such that neither $G$ nor its complement $\overline G$ contains an appearance of a $K_4$-enlargement or an overshadowed appearance of $K_4$, and let $L$ be a maximal striation in $G$ with strips $S_i=(A_i,C_i,B_i)$ $(1\le i\le m)$ and antistrips $T_j=(X_j,Z_j,Y_j)$ $(1\le j\le n)$. Write $V(L)$ for the union of their vertex sets. For a vertex $f\notin V(L)$ let $N_L(f)$ be its set of neighbours in $V(L)$. As in the proof of 9.6, let $N$ be the set of vertices $f\notin V(L)$ such that $N_L(f)$ resolves $L$, and $M$ the set of the other vertices outside $V(L)$ (by 9.4 their neighbour sets are local with respect to $L$).
--
--   Assume that $N$ is complete to $V(S_1)\cup\dots\cup V(S_m)$ and $M$ is anticomplete to $V(T_1)\cup\dots\cup V(T_n)$ (the conclusion of claim (1) and its complement). If $M$ and $N$ are both nonempty, then $G$ admits a balanced skew partition.
--
--   This is claim (2) in the proof of 9.6.
--
--   **Formalization Note** Strips, antistrips, striations, local and resolving sets are those of the mission's `StrongPerfectGraph.DoubleSplit` definitions; lengths of rungs are numbers of edges, so a rung of length one is a list with two vertices.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02 , Section 9, proof of 9.6 (p. 117-118), claim (2)

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9B

theorem claim2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (hN : ∀ f, f ∉ L.verts → ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ s ∈ L.allStripVerts, G.Adj f s)
    (hM : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t)
    (f₁ : V) (hf₁ : f₁ ∉ L.verts) (h₁ : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₁ v})
    (f₂ : V) (hf₂ : f₂ ∉ L.verts) (h₂ : ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₂ v}) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S9B
