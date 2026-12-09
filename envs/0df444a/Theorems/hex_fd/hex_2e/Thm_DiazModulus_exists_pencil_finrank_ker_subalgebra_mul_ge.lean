-- Prove2me | Theorems.hex_fd.hex_2e.Thm_DiazModulus_exists_pencil_finrank_ker_subalgebra_mul_ge
-- name    : DiazModulus.exists_pencil_finrank_ker_subalgebra_mul_ge
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:56.553368+00:00
-- url     : https://prove2.me/theorems/fd2ea303-d563-55f6-83ea-c89bfa806da9
-- title:
--   Lemma G without curves, over any field: if B has codimension p ≥ 2 in k[X]/(w), some independent a, b have dim{z : az, bz ∈ N} + 2p ≥ m + 1
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, p \ge 0$, $w$ nonzero with $\deg w \le m + 1$, $f_0$ coprime to $w$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$ and $p \ge 2$, and $N = \{f \in P_m : \bar f = b \bar f_0 \text{ for some } b \in B\}$. Then there are linearly independent $a, b \in k[X]$ with $m + 1 \le \dim\{z \in k[X] : az \in N,\ bz \in N\} + 2p$.
-- source:
--   Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026) (some h has a(h) ≤ p), by linear algebra in k[X]/(w) over any field, instead of glued curves and Riemann–Roch: h = q₂/q₁ with q₁, q₂ from Lemma Q, and Proposition U. Proved from DiazModulus.two_le_finrank_residue_orthogonal_degreeLT, DiazModulus.finrank_pencil_ker_subalgebra_mul_add_ge and DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- **Lemma G, curve-free** (corollary of `two_le_finrank_residue_orthogonal_degreeLT` + `finrank_pencil_ker_subalgebra_mul_add_ge` with `r = ρ − p`). For a subalgebra `B ⊆ k[X]/(w)` of codimension `p ≥ 2` there
is a pencil `(a, b)` with `dim {z : az, bz ∈ N(w, B, f₀)} ≥ dim N − p = m + 1 − 2p`
(equivalently `a(h) ≤ p` for `h = a/b`). -/
theorem exists_pencil_finrank_ker_subalgebra_mul_ge {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      m + 1 ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k a) ⊓ N.comap (LinearMap.mulLeft k b)) + 2 * p := by
  sorry

end DiazModulus
