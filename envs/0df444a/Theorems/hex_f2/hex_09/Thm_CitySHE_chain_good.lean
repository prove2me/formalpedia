-- Prove2me | Theorems.hex_f2.hex_09.Thm_CitySHE_chain_good
-- name    : CitySHE.chain_good
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:07.209173+00:00
-- url     : https://prove2.me/theorems/f209885b-abc2-560d-af5b-3173f4841273
-- title:
--   Goodness of degree-d straight-line evaluation
-- statement:
--   Let $D_{ij}$, for $i<M$ and $j<d$, be $(t,\varepsilon)$-good distributions for $\mu_{ij}$ under $s$, sampled from independent coins. Then
--   $$\sum_{i<M}\ C_{i,0}\bigl(C_{i,1}(\cdots C_{i,d-1})\bigr),\qquad C_{ij}\sim D_{ij},$$
--   is $\bigl(M t^d,\ M\varepsilon\sum_{j<d}t^j\bigr)$-good for $\sum_{i<M}\prod_{j<d}\mu_{ij}$. (For $d=0$ the empty product is the identity matrix.)
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Sums of straight-line products** (proof of Theorem 3.1, correctness). Let `D i j` be
independent `(t, ε)`-good distributions for `μ i j`, for `i < M` and `j < d`. Then
`Σᵢ Cᵢ₀ (Cᵢ₁ (⋯ C_{i,d-1}))`, each product taking a fresh left operand, is
`(M tᵈ, M ε Σ_{j<d} tʲ)`-good for `Σᵢ Πⱼ μᵢⱼ`. -/
theorem chain_good {q n : ℕ} [NeZero q] {Ω : Type} [Fintype Ω] {M d : ℕ}
    (D : Fin M → Fin d → Ω → Mat q n) (s : Fin n → ZMod q) (μ : Fin M → Fin d → ZMod q)
    (t : ℕ) (ε : ℝ) (h : ∀ i j, Good (D i j) s (μ i j) t ε) :
    Good (fun ω : Fin M → Fin d → Ω => ∑ i, (List.ofFn fun j => D i j (ω i j)).prod) s
      (∑ i, (List.ofFn fun j => μ i j).prod) (M * t ^ d)
      (M * (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j)) := by
  sorry

end CitySHE
