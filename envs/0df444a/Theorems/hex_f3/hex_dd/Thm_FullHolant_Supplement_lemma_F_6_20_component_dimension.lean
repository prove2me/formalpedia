-- Prove2me | Theorems.hex_f3.hex_dd.Thm_FullHolant_Supplement_lemma_F_6_20_component_dimension
-- name    : FullHolant.Supplement.lemma_F_6_20_component_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:53:59.037942+00:00
-- url     : https://prove2.me/theorems/f3dd024b-01bf-5ee7-af92-5ea67ae837b3
-- title:
--   Lemma F.6.20 (proof) — the translation spaces of two matching cosets meet in dimension equal to the number of components of the union of the matchings
-- statement:
--   Let $\sigma,\tau$ be two perfect matchings of the variable set $[m]$, written as involutions, and let $G$ be the graph on $[m]$ whose edges are the edges of $\sigma$ together with those of $\tau$. Common edges are allowed; they form two-cycles of the union. Let $b$ be the number of connected components of $G$.
--   1. The intersection of the two translation spaces
--   $$L_\sigma\cap L_\tau=\{y\in\mathbb F_2^m:\ y_u=y_{\sigma(u)}\text{ and }y_u=y_{\tau(u)}\text{ for all }u\}$$
--   consists exactly of the vectors constant on each component of $G$, so it has $2^b$ elements: its dimension is $b$.
--   2. Consequently, two intersecting matching cosets
--   $$C_\sigma=\{x:\ x_u\oplus x_{\sigma(u)}=a_{u\sigma(u)}\},\qquad C_\tau=\{x:\ x_u\oplus x_{\tau(u)}=b_{u\tau(u)}\}$$
--   meet in exactly $2^b$ points. In the statement the offsets are those of a common point $x^{(0)}$.
--
--   The union of two perfect matchings is a disjoint union of alternating even cycles. With $k=m/2$ edges in each matching, $b=k$ exactly when the matchings coincide. In the proof of Lemma F.6.20 the pairwise intersections of the three supports are hyperplanes of the $k$-dimensional cosets, which forces $b=k-1$. Then exactly one component is a four-cycle and all other edges coincide.
--
--   **Formalization Note.** The graph is any `SimpleGraph` whose adjacency is $u\ne v$ and ($v=\sigma(u)$ or $v=\tau(u)$). The number of components is `Nat.card G.ConnectedComponent`. The matchings are only required to be involutions, since fixed points add isolated vertices and do not affect the counting argument.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('The union of two perfect matchings is a disjoint union of alternating even cycles, counting a common edge as a two-cycle. If there are k = m/2 edges and b components, the intersection of their translation spaces has dimension b.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_20_component_dimension {m : ℕ} (σ τ : Fin m → Fin m) (hσ : ∀ u, σ (σ u) = u) (hτ : ∀ u, τ (τ u) = u)
    (G : SimpleGraph (Fin m))
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (v = σ u ∨ v = τ u)) :
    Nat.card {y : Fin m → Bool // ∀ u, y u = y (σ u) ∧ y u = y (τ u)} =
        2 ^ Nat.card G.ConnectedComponent ∧
    ∀ x₀ : Fin m → Bool,
      Nat.card {x : Fin m → Bool // ∀ u, (x u ^^ x (σ u)) = (x₀ u ^^ x₀ (σ u)) ∧
          (x u ^^ x (τ u)) = (x₀ u ^^ x₀ (τ u))} =
        2 ^ Nat.card G.ConnectedComponent := by sorry

end FullHolant.Supplement
