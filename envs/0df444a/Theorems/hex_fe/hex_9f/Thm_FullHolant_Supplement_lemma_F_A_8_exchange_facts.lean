-- Prove2me | Theorems.hex_fe.hex_9f.Thm_FullHolant_Supplement_lemma_F_A_8_exchange_facts
-- name    : FullHolant.Supplement.lemma_F_A_8_exchange_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:08.510136+00:00
-- url     : https://prove2.me/theorems/fe9f5646-7831-4267-8c88-2bf9dfcc8826
-- title:
--   Proposition F.A.8 — plane/nonplane exchanges, the odd triangle (F.65), and plane–pair incidence
-- statement:
--   Identify $V = \mathbb F_2^3$ with the labels $0, \dots, 7$ through their three-bit binary expansions. For a four-subset $S \subseteq V$ put $\sigma(S) = \bigoplus_{s \in S} s$. A four-set is an **affine plane** when $\sigma(S) = 0$, and a **nonplane** otherwise. For $p \in S$ and $q \notin S$, write $S' = S \triangle \{p, q\}$.
--
--   1. **Planes exchange to nonplanes.** If $S$ is a plane, then $S'$ is a nonplane.
--   2. **Exchange rule for nonplanes.** If $S$ is a nonplane, then
--   $$S' \text{ is a nonplane} \iff \sigma(S) \neq p + q.$$
--   Combined with $\sigma(S) \neq 0$, this is the paper's condition $\sigma(S) \notin \{0, p+q\}$.
--   3. **The odd triangle (F.65).** The sets $\{0,1,2,4\}$, $\{0,1,2,5\}$ and $\{0,2,4,5\}$ are nonplanes, and each is obtained from the previous one by an exchange (swapping $4 \to 5$, then $1 \to 4$, then $5 \to 1$):
--   $$0124 \;—\; 0125 \;—\; 0245 \;—\; 0124.$$
--   4. **Alternation kills coefficients.** If $c_1 = -c_0$, $c_2 = -c_1$ and $c_0 = -c_2$ in $\mathbb C$, then $c_0 = c_1 = c_2 = 0$.
--   5. **Every pair meets a plane.** For distinct $p, q \in V$ there is an affine plane $S$ with $p \in S$ and $q \notin S$.
--
--   In Proposition F.A.8 the second line of (F.63) gives $c_{S'} = -c_S$ on every exchange edge between nonplanes. Items 3–4 show that this sign rule forces the coefficients on the triangle to vanish, and connectivity of the exchange graph spreads the vanishing to all nonplanes. Item 1 turns the first line of (F.63) into $c_S = \lambda_{pq} \neq 0$ on planes, and item 5 makes every $\lambda_{pq}$ incident with some plane. This is how the fourteen plane coefficients are shown to share a single nonzero value.
--
--   **Formalization Note.** Four-sets are `Finset (Fin 8)`. The condition $\sigma(S) = 0$ is written coordinatewise: for each bit $b < 3$, the number of elements of $S$ with bit $b$ set is even. The condition $\sigma(S) = p + q$ is written as: bit $b$ of $p \oplus q$ is set iff that count is odd. Items 1, 2, 3 and 5 are checked by kernel evaluation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.A.8 ('For a nonplane S, the exchanged set S′ = S △ {p,q} is again a nonplane exactly when σ(S) ∉ {0, p+q} ... In binary labelling it contains the triangle below ... 0124—0125—0245—0124 (F.65). The three xor sums are 7, 6, 3, while the corresponding swap directions are 1, 5, 4 ... Alternating around Equation (F.65) and using characteristic zero forces the three coefficients on the triangle to vanish ... Let S now be a plane and let p ∈ S, q ∉ S. Then S′ = S △ {p,q} has xor p+q ≠ 0, so it is a nonplane ... Every pair {p,q} is incident with a plane'), pp.F-78–F-79 (PDF pp.96–97).

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace FullHolant.Supplement

theorem lemma_F_A_8_exchange_facts :
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) →
      ¬ ∀ b : Fin 3, Even ((insert q (S.erase p)).filter (fun t => t.val.testBit b.val)).card) ∧
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ p ∈ S, ∀ q ∉ S,
      ¬ (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) →
      ((¬ ∀ b : Fin 3, Even ((insert q (S.erase p)).filter (fun t => t.val.testBit b.val)).card) ↔
        ¬ ∀ b : Fin 3, (¬ Even (S.filter (fun t => t.val.testBit b.val)).card ↔
            (p.val ^^^ q.val).testBit b.val))) ∧
    (¬ (∀ b : Fin 3, Even (({0, 1, 2, 4} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ¬ (∀ b : Fin 3, Even (({0, 1, 2, 5} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ¬ (∀ b : Fin 3, Even (({0, 2, 4, 5} : Finset (Fin 8)).filter (fun t => t.val.testBit b.val)).card) ∧
     ({0, 1, 2, 5} : Finset (Fin 8)) = insert 5 (({0, 1, 2, 4} : Finset (Fin 8)).erase 4) ∧
     ({0, 2, 4, 5} : Finset (Fin 8)) = insert 4 (({0, 1, 2, 5} : Finset (Fin 8)).erase 1) ∧
     ({0, 1, 2, 4} : Finset (Fin 8)) = insert 1 (({0, 2, 4, 5} : Finset (Fin 8)).erase 5)) ∧
    (∀ c₀ c₁ c₂ : ℂ, c₁ = -c₀ → c₂ = -c₁ → c₀ = -c₂ → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
    (∀ p q : Fin 8, p ≠ q → ∃ S : Finset (Fin 8), S.card = 4 ∧
      (∀ b : Fin 3, Even (S.filter (fun t => t.val.testBit b.val)).card) ∧ p ∈ S ∧ q ∉ S) := by sorry

end FullHolant.Supplement
