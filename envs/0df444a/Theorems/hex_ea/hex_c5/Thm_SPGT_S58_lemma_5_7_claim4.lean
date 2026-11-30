-- Prove2me | Theorems.hex_ea.hex_c5.Thm_SPGT_S58_lemma_5_7_claim4
-- name    : SPGT.S58.lemma_5_7_claim4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:08.628278+00:00
-- url     : https://prove2.me/theorems/eac5f7e2-d5e3-5b5e-8b27-9d3e18c2f5c6
-- title:
--   CRST 5.7, claim (4): no three disjoint $X$-edges at a component of $H\setminus X$
-- statement:
--   Let $J$ be a 3-connected graph and let $H$ be a subdivision of $J$: each vertex $w$ of $J$ is a *branch-vertex* $\varphi(w)$ of $H$, and each edge $uv$ of $J$ is replaced by a track (path) $P_{uv}=(p_0,\dots,p_L)$ of $H$ from $p_0=\varphi(u)$ to $p_L=\varphi(v)$, the *branch* of $uv$ ($P_{vu}$ is its reverse). Branches are internally disjoint, avoid the other branch-vertices in their interiors, and cover all vertices and edges of $H$. Fix a proper 2-colouring of $H$, and let $X\subseteq E(H)$ be such that there is no track of $H$ of even length at least $4$ whose two end-edges are in $X$ and whose other edges are not in $X$.
--
--   Then there do not exist a connected subgraph $A$ of $H\setminus X$ and three pairwise disjoint edges $x_1,x_2,x_3\in X$ such that each $x_i$ has at least one end in $V(A)$.
--
--   Equivalently (taking $A$ maximal), for every vertex $x_0$ of $H$, among the edges of $X$ having an end in the component of $x_0$ in the graph $H\setminus X$ (the graph $H$ with the edges of $X$ deleted) there are no three pairwise disjoint ones.
--
--   **Formalization Note** The component of $x_0$ in $H\setminus X$ is expressed as the reflexive-transitive closure of adjacency along edges not in $X$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, pp. 79-80, proof of 5.7, statement (4)

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision

open StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_5_7_claim4 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (x₀ : U) :
    ¬ ∃ e₁ e₂ e₃ : Sym2 U, e₁ ∈ X ∧ e₂ ∈ X ∧ e₃ ∈ X ∧
      (∀ z, z ∈ e₁ → z ∉ e₂) ∧ (∀ z, z ∈ e₁ → z ∉ e₃) ∧ (∀ z, z ∈ e₂ → z ∉ e₃) ∧
      (∃ z ∈ e₁, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) ∧
      (∃ z ∈ e₂, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) ∧
      (∃ z ∈ e₃, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) := by sorry

end SPGT.S58
