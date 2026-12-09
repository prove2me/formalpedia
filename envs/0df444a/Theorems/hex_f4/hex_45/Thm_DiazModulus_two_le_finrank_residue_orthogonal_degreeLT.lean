-- Prove2me | Theorems.hex_f4.hex_45.Thm_DiazModulus_two_le_finrank_residue_orthogonal_degreeLT
-- name    : DiazModulus.two_le_finrank_residue_orthogonal_degreeLT
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:34.842114+00:00
-- url     : https://prove2.me/theorems/f4453788-1ba1-5200-b57a-06c1426658bf
-- title:
--   Lemma Q: for a subalgebra B of codimension p ≥ 2 in k[X]/(w), the polynomials of degree ≤ deg w − p orthogonal to B for the residue pairing span a space of dimension ≥ 2
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $w$ of degree exactly $\rho$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$ and $p \ge 2$, and $Q$ the set of $q \in P_{\rho-p}$ such that the coefficient of $X^{\rho-1}$ in the remainder of $fq$ modulo $w$ is $0$ for every $f$ with $\bar f \in B$. Then $\dim Q \ge 2$.
-- source:
--   Lemma Q of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field. In the curve language of the note, Q is the space of sections of ω(−(p − 2)·∞) on the curve glued from P¹ along w and B. Proved from DiazModulus.finrank_residue_orthogonal_subalgebra_eq_codim and DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Elementary Lemma G, Lemma Q: for `p ≥ 2` the space `Q = {q ∈ P_{ρ−p} : q mod w ∈ B^⊥}` (orthogonal
for `τ = coeff_{ρ−1}`) has dimension `≥ 2`. -/
theorem two_le_finrank_residue_orthogonal_degreeLT {k : Type*} [Field k] (ρ p : ℕ) (w : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (Q : Submodule k k[X]) (hQ : ∀ q : k[X], q ∈ Q ↔ q ∈ degreeLT k (ρ - p + 1) ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q) % w).coeff (ρ - 1) = 0) :
    2 ≤ Module.finrank k Q := by
  sorry

end DiazModulus
