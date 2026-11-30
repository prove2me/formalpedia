-- Prove2me | Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
-- name    : RSGPaper.thm_3_2_supporting_subgroup_criterion
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:42:54.749353+00:00
-- url     : https://prove2.me/theorems/f43716d4-8086-51a8-b002-1cd54127a313
-- title:
--   Supporting subgroup criterion
-- statement:
--   Let $G$ be a finite simple graph and let the index set $\mathcal I$ be $V\sqcup E$, $E$ or $V$ (full, edge-only or vertex-only systems). Then:
--
--   1. a subgroup $H\le\operatorname{Aut}(G)$ is an equivariant support of some system indexed by $\mathcal I$ if and only if every $H$-orbit on $\mathcal I$ has a representative $a$ such that the centre of the stabilizer $\operatorname{Stab}_H(a)$ contains a valid witness of $a$;
--   2. every system has its witness group $\langle s_a : a\in\mathcal I\rangle$ as an equivariant support;
--   3. if $G$ is connected, every equivariant support of a full or edge-only system is transitive on the vertices.
--
--   Here $H$ is an equivariant support of $(s_a)$ when every $s_a$ lies in $H$ and $s_{h(a)}=hs_ah^{-1}$ for all $h\in H$, $a\in\mathcal I$. The criterion reduces recognition to the existence of one subgroup with suitable central involutions and is the main tool of the paper.
--
--   **Formalization Note** The centre condition is stated as: some $f\in H$ valid at the representative $b$ commutes with every element of $H$ fixing $b$ (a valid witness at $b$ automatically fixes $b$).
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 3.2 (p. 7)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem thm_3_2_supporting_subgroup_criterion {V : Type} [Finite V] (G : SimpleGraph V)
    (k : IndexKind) :
    (∀ H : Subgroup (Equiv.Perm V), H ≤ GraphAut G →
      ((∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H σ) ↔
        CentralWitnessCriterion G k H)) ∧
    (∀ σ : IdxType G k → GraphAut G, IsSystem G k σ → Supports G k (witnessGroup G k σ) σ) ∧
    (k ≠ IndexKind.vertex → G.Connected →
      ∀ (H : Subgroup (Equiv.Perm V)) (σ : IdxType G k → GraphAut G),
        IsSystem G k σ → Supports G k H σ → ∀ u v : V, ∃ h ∈ H, h u = v) := by sorry

end RSGPaper
