-- Prove2me | Theorems.hex_e5.hex_73.Thm_DiazModulus_finrank_residue_orthogonal_subalgebra_eq_codim
-- name    : DiazModulus.finrank_residue_orthogonal_subalgebra_eq_codim
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:34.759915+00:00
-- url     : https://prove2.me/theorems/e573590d-3722-547c-acf4-91f507e891e7
-- title:
--   For a subalgebra B of codimension p in k[X]/(w), the polynomials of degree < deg w orthogonal to B for the residue pairing form a space of dimension p, stable under B
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $w$ of degree exactly $\rho \ge 1$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$, and $G$ the set of $g \in P_{\rho-1}$ such that the coefficient of $X^{\rho-1}$ in the remainder of $fg$ modulo $w$ is $0$ for every $f$ with $\bar f \in B$. Then $\dim G = p$, and the remainder of $fg$ modulo $w$ lies in $G$ whenever $g \in G$ and $\bar f \in B$.
-- source:
--   (L1) and (L2) of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field: dim B^⊥ = p, and B^⊥ is a B-module. Standard duality. Proved from DiazModulus.residue_pairing_degreeLT_nondegenerate and DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `H⁰(ω) ≅ B^⊥`: the residue-orthogonal of a subalgebra `B` of codimension `p` has dimension `p`
and is a `B`-module. -/
theorem finrank_residue_orthogonal_subalgebra_eq_codim {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ) (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ)
    (B : Subalgebra k (AdjoinRoot w)) (p : ℕ)
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (G : Submodule k k[X]) (hG : ∀ g : k[X], g ∈ G ↔ g ∈ degreeLT k ρ ∧
      ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * g) % w).coeff (ρ - 1) = 0) :
    Module.finrank k G = p ∧ ∀ g ∈ G, ∀ f : k[X], AdjoinRoot.mk w f ∈ B → (f * g) % w ∈ G := by
  sorry

end DiazModulus
