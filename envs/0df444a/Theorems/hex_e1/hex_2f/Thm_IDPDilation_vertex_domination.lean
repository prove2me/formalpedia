-- Prove2me | Theorems.hex_e1.hex_2f.Thm_IDPDilation_vertex_domination
-- name    : IDPDilation.vertex_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:22.774011+00:00
-- url     : https://prove2.me/theorems/e12f4fdb-e5eb-5e18-9651-d33ed1fc8283
-- title:
--   A point of a bounded standard-form polytope dominates $\tfrac1{n+1}$ times some vertex (Ligthart, proof of Claim 25.1)
-- statement:
--   Let $B\in\mathbb R^{m\times n}$ and $e\in\mathbb R^m$, and suppose the polyhedron
--
--   $$Q=\{x'\in\mathbb R^n_{\ge0}: Bx'=e\}$$
--
--   is bounded. Then for every $x\in Q$ there is a vertex $u$ of $Q$ with
--
--   $$u\ \le\ (n+1)\,x\qquad\text{coordinatewise}.$$
--
--   Here a vertex of $Q$ is a point $u\in Q$ whose support columns $\{B_{\cdot j}: u_j\neq0\}$ are linearly independent (a basic feasible solution).
--
--   In the proof of Claim 25.1 (Lemma 25) this is the step obtained from the Minkowski–Weyl and Carathéodory theorems: $x$ is a convex combination of at most $n+1$ vertices, so one vertex $u$ carries weight at least $1/(n+1)$ and, all terms being nonnegative, $x\ge u/(n+1)$. The vertex $u$ then determines a basis $U$ of $B$ with $e\in\operatorname{cone}U$, which is used to extract an integer subsolution from $x$.
--
--   **Formalization Note** Boundedness is stated as a uniform upper bound $R$ on all coordinates of points of $Q$ (in the application, $Q$ lies in the simplex $\mathbf 1^\top x'=e_0$). The vertex condition is linear independence of the support columns.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 34, proof of Claim 25.1 (inside the proof of Lemma 25): 'By the Minkowski-Weyl theorem, we may write x = Σ ζ_j u_j + Σ η_j l_j … By Caratheodory's theorem, we can assume that there are at most n+1 nonzero multipliers ζ_j. In particular, there must exist a j with ζ_j ≥ 1/(n+1). Since all terms in the decomposition of x are nonnegative, it follows that x ≥ u_j/(n+1).' Cited as [Lig26] in the mission source (Corollary 15 / Lemma 14).

import Mathlib

namespace IDPDilation

theorem vertex_domination {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ)
    (hbdd : ∃ R : ℝ, ∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = e i) →
      ∀ j, x' j ≤ R)
    (x : Fin n → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ i, ∑ j, B i j * x j = e i) :
    ∃ u : Fin n → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, B i j * u j = e i) ∧
      LinearIndependent ℝ (fun j : {j : Fin n // u j ≠ 0} => fun i => B i j.1) ∧
      ∀ j, u j ≤ ((n : ℝ) + 1) * x j := by sorry

end IDPDilation
