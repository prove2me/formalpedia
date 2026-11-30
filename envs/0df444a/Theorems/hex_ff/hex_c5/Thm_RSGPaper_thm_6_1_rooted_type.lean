-- Prove2me | Theorems.hex_ff.hex_c5.Thm_RSGPaper_thm_6_1_rooted_type
-- name    : RSGPaper.thm_6_1_rooted_type
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T00:07:38.916419+00:00
-- url     : https://prove2.me/theorems/ffc548a0-135c-5370-bb19-c3049cf0525a
-- title:
--   The rooted vertex operation is determined by $(N,\theta)$
-- statement:
--   Let $(G,(s_a))$ and $(G',(s'_a))$ be primitive full systems on connected finite graphs with at least one edge, with displacement groups $N$ and $N'$, and roots $o\in V(G)$, $o'\in V(G')$. Let $\theta$ and $\theta'$ be conjugation by $s_o$ on $N$ and by $s'_{o'}$ on $N'$. Then the rooted vertex operations $(V(G),\triangleright,o)$ and $(V(G'),\triangleright',o')$, with $x\triangleright y=s_x(y)$, are isomorphic if and only if there is a group isomorphism $\psi:N\to N'$ with $\psi\circ\theta=\theta'\circ\psi$.
--
--   So the rooted vertex operation is determined by the pair $(N,\theta)$.
--
--   **Formalization Note** The intertwining $\psi\circ\theta=\theta'\circ\psi$ is stated elementwise: whenever $m=s_o n s_o^{-1}$, then $\psi(m)=s'_{o'}\psi(n)s'^{-1}_{o'}$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 6.1, second and third sentences (p. 12)

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive

open RSGRecognition

namespace RSGPaper

theorem thm_6_1_rooted_type {V V' : Type} [Finite V] [Finite V'] (G : SimpleGraph V)
    (G' : SimpleGraph V') (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    (hconn' : G'.Connected) (hedge' : G'.edgeSet.Nonempty)
    (σ : Index G → GraphAut G) (σ' : Index G' → GraphAut G')
    (hσ : IsPrimitiveSystem G σ) (hσ' : IsPrimitiveSystem G' σ') (o : V) (o' : V') :
    (∃ e : V ≃ V', e o = o' ∧ ∀ x y, e (vertexOp σ x y) = vertexOp σ' (e x) (e y)) ↔
      ∃ ψ : displacementGroup (vertexLabel σ) ≃* displacementGroup (vertexLabel σ'),
        ∀ n m : displacementGroup (vertexLabel σ),
          m.val = vertexLabel σ o * n.val * (vertexLabel σ o)⁻¹ →
            (ψ m).val = vertexLabel σ' o' * (ψ n).val * (vertexLabel σ' o')⁻¹ := by sorry

end RSGPaper
