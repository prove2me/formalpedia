-- Prove2me | Theorems.hex_ef.hex_dd.Thm_MulticolourRamsey_lemma_5_2
-- name    : MulticolourRamsey.lemma_5_2
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T12:09:22.771382+00:00
-- url     : https://prove2.me/theorems/efdd09e1-20d5-594f-800e-276ed57df27a
-- title:
--   Lemma 5.2 — a near-regular reservoir with monochromatic books
-- statement:
--   Fix $r\ge 1$, positive $\varepsilon$, and an $r$-colouring of the edges of $K_n$. There are pairwise disjoint spine sets $A_1,\ldots,A_r$ and a reservoir $W$ disjoint from every spine with these properties.
--
--   - Every edge in $A_i\cup W$ with at least one endpoint in $A_i$ has colour $i$.
--   - Every vertex of $W$ has at least $(1/r-\varepsilon)|W|-1$ neighbours in $W$ in each colour.
--   - The reservoir has size at least $n((1+\varepsilon)/r)^{\sum_i |A_i|}$.
--
--   The Lean statement also covers $r=0$ when the colouring exists. All colour-indexed clauses are vacuous and the empty exponent gives weight one for the full reservoir.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2, §5, Lemma 5.2. https://arxiv.org/html/2410.17197v2#S5

import Mathlib
open scoped BigOperators

namespace MulticolourRamsey

theorem lemma_5_2 (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧
      (∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i) ∧
      (∀ (i : Fin r) (b : Fin n), b ∈ W →
        (1 / (r : ℝ) - ε) * (W.card : ℝ) - 1 ≤
          (((W.erase b).filter (fun u =>
            (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ)) ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := by sorry
end MulticolourRamsey
