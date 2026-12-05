-- Prove2me | Theorems.hex_ed.hex_a0.Thm_ParamComplexity_search_tree_le_phi_pow
-- name    : ParamComplexity.search_tree_le_phi_pow
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T22:22:34.617238+00:00
-- url     : https://prove2.me/theorems/eda0239c-b2cb-5a10-ac64-e7876058fb35
-- title:
--   Teorema 3: binary search tree bounded by $1.6181^k$
-- statement:
--   ## Teorema 3 — Bounding the binary search tree: $O(n^{O(1)}\,1.6181^k)$
--
--   **Statement.** Let $T : \mathbb{N} \to \mathbb{N}$ be the number of leaves of the
--   recursive search tree for Vertex Cover which, for $k \ge 2$, branches into two
--   subproblems and satisfies $T(k) \le T(k-1) + T(k-2)$, with base values
--   $T(0) \le 1$ and $T(1) \le 1$. Then $(T\,k : \mathbb{R}) \le 1.6181^k$; combined
--   with the polynomial work per node this gives the running time bound below.
--
--   Verbatim (Teorema 3): *"COBERTURA POR VÉRTICES pode ser resolvido em tempo
--   $O(n^{O(1)}1{,}6181^k)$."* (The source writes the constant with a decimal
--   comma, `1,6181`, transcribed here as `1.6181`.)
--
--   Verbatim (proof): *"Seja $k \ge 2$. Então, temos $T(k) \le T(k-1)+T(k-2)$ e,
--   pela hipótese de indução, $T(k) \le 1{,}6181^{k-1} + 1{,}6181^{k-2} \le
--   1{,}6181^{k-2}(1+1{,}6181) \le 1{,}6181^k$, onde a última desigualdade é válida
--   pois $1 + 1{,}6181 \le 1{,}6181^2$, o que pode ser facilmente verificado."*
--
--   Modeling: the statement is purely arithmetical — a real-valued sequence with
--   recurrence $T\,k \le T\,(k-1) + T\,(k-2)$ for $k \ge 2$ and bases $\le 1$ is
--   bounded by $1.6181^k$. The key numeric fact ($1 + 1.6181 \le 1.6181^2$) is
--   already in Mathlib-friendly form via `simp` / `nlinorm` after squaring.
-- source:
--   V. F. dos Santos & U. S. Souza, Chapter 5, Teorema 3 (p. 241)

import Mathlib

namespace ParamComplexity

/-- **Teorema 3 (bounding the search tree, vertex cover).** If the maximum number of
leaves `T` of a search-tree procedure satisfies `T(k) = 1` for `k ≤ 1` and the
recurrence `T(k) ≤ T(k-1) + T(k-2)` for `k ≥ 2` (branching on the two endpoints of an
edge), then `T(k) ≤ 1.6181 ^ k`; vertex cover is solvable in time
`O(n ^ O(1) · 1.6181 ^ k)`. -/
theorem search_tree_le_phi_pow (T : ℕ → ℕ) (h0 : T 0 ≤ 1) (h1 : T 1 ≤ 1)
    (hrec : ∀ k ≥ 2, T k ≤ T (k - 1) + T (k - 2)) :
    ∀ k : ℕ, (T k : ℝ) ≤ 1.6181 ^ k := by
  sorry

end ParamComplexity
