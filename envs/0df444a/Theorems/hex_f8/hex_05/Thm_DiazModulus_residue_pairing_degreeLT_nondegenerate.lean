-- Prove2me | Theorems.hex_f8.hex_05.Thm_DiazModulus_residue_pairing_degreeLT_nondegenerate
-- name    : DiazModulus.residue_pairing_degreeLT_nondegenerate
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:03.289904+00:00
-- url     : https://prove2.me/theorems/f8053644-0b97-53c3-a409-652ccf975682
-- title:
--   The residue pairing (f, g) ↦ coefficient of X^{ρ−1} in fg mod w is nondegenerate on P_{ρ−1}, ρ = deg w ≥ 1
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. Let $k$ be a field, $w \in k[X]$ of degree exactly $\rho \ge 1$, and $g \in P_{\rho-1}$. If for every $f \in P_{\rho-1}$ the coefficient of $X^{\rho-1}$ in the remainder of $fg$ modulo $w$ is $0$, then $g = 0$.
-- source:
--   (L1) of the elementary proof of Lemma G of C. Perassi, research note on configurations in spaces of polynomials (2026), by linear algebra in k[X]/(w) over any field. Standard. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Residue/trace duality on `k[X]/(w)` (`w ≠ 0` of degree `ρ ≥ 1`): `(f, g) ↦ coeff_{ρ−1}(fg mod w)`
is nondegenerate on `P_{ρ−1}`. -/
theorem residue_pairing_degreeLT_nondegenerate {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ) (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ)
    (g : k[X]) (hg : g ∈ degreeLT k ρ)
    (h : ∀ f ∈ degreeLT k ρ, ((f * g) % w).coeff (ρ - 1) = 0) : g = 0 := by
  sorry

end DiazModulus
