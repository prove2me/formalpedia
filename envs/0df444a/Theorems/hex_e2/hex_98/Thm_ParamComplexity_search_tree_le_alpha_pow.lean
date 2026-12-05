-- Prove2me | Theorems.hex_e2.hex_98.Thm_ParamComplexity_search_tree_le_alpha_pow
-- name    : ParamComplexity.search_tree_le_alpha_pow
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T22:22:46.315471+00:00
-- url     : https://prove2.me/theorems/e29838c0-a058-59d7-b0cf-0822d5a96d13
-- title:
--   Teorema 5: ternary search tree bounded by $1.4656^k$
-- statement:
--   ## Teorema 5 — Bounding the ternary search tree: $O(n^{O(1)}\,1.4656^k)$
--
--   **Statement.** Let $T : \mathbb{N} \to \mathbb{N}$ be the number of leaves of the
--   third Vertex Cover search tree (Algorithm 3), which recurses only on vertices of
--   degree at least $3$, so that for $k \ge 3$ it satisfies $T(k) \le T(k-1) +
--   T(k-3)$, with base values $T(0), T(1), T(2) \le 1$. Then
--   $(T\,k : \mathbb{R}) \le 1.4656^k$.
--
--   Verbatim (Teorema 5): *"COBERTURA POR VÉRTICES pode ser resolvido em tempo
--   $O(n^{O(1)}1{,}4656^k)$."* (Decimal comma `1,4656` transcribed as `1.4656`.)
--
--   Verbatim (context): *"Assim, como no caso acima o algoritmo só fazia chamadas
--   recursivas com vértices de grau pelo menos 2, agora estas chamadas só ocorrerão
--   para vértices com grau pelo menos três. Assim, nossa relação de recorrência para
--   o número de nós também é alterada, passando a ser $T(k) \le T(k-1)+T(k-3)$ para
--   $k \ge 3$ e $T(k)=1$, nos demais casos."*
--
--   Modeling: with base cases $T(k) \le 1$ for $k \le 2$, the induction goes
--   through with **no** constant-factor slack: the crux is
--   $1.4656^3 \ge 1.4656^2 + 1$, i.e. $1.4656^3 - 1.4656^2 - 1 \ge 0$
--   (numerically $3.14808 \ge 3.14798$), so
--   $T(k) \le 1.4656^{k-1} + 1.4656^{k-3} \le 1.4656^{k-3}(1.4656^2 + 1) \le
--   1.4656^k$.
-- source:
--   V. F. dos Santos & U. S. Souza, Chapter 5, Teorema 5 (p. 242)

import Mathlib

namespace ParamComplexity

/-- **Teorema 5 (bounding the search tree, vertex cover).** If the maximum number of
leaves `T` of a search-tree procedure satisfies `T(k) = 1` for `k ≤ 2` and the
recurrence `T(k) ≤ T(k-1) + T(k-3)` for `k ≥ 3` (branching on a maximum-degree vertex
or all of its neighbours, maximum degree at least three), then `T(k) ≤ 1.4656 ^ k`;
vertex cover is solvable in time `O(n ^ O(1) · 1.4656 ^ k)`. -/
theorem search_tree_le_alpha_pow (T : ℕ → ℕ) (h0 : T 0 ≤ 1) (h1 : T 1 ≤ 1) (h2 : T 2 ≤ 1)
    (hrec : ∀ k ≥ 3, T k ≤ T (k - 1) + T (k - 3)) :
    ∀ k : ℕ, (T k : ℝ) ≤ 1.4656 ^ k := by
  sorry

end ParamComplexity
