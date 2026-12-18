-- Prove2me | Theorems.hex_fa.hex_e3.Thm_CarbonPricingTraffic_theorem_5_2_hadamard_sharp
-- name    : CarbonPricingTraffic.theorem_5_2_hadamard_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:18:13.767563+00:00
-- url     : https://prove2.me/theorems/fae3e03b-87be-59a2-aed6-7bd44f5b4bcb
-- title:
--   Theorem 5.2 (strengthened bound): $|\det A|\le(\sqrt\eta\,\mu)^\eta$
-- statement:
--   Let $A$ be a real $\eta\times\eta$ matrix whose entries satisfy $|A_{ij}|\le\mu$, where $\mu\ge0$. Then:
--
--   1. every column has Euclidean norm at most $\sqrt\eta\,\mu$, and Hadamard's inequality gives
--   $$
--   |\det A|\le(\sqrt\eta\,\mu)^{\eta}=\eta^{\eta/2}\mu^{\eta};
--   $$
--   2. this improves the bound used in the paper: $(\sqrt\eta\,\mu)^\eta\le(\eta\mu)^\eta$;
--   3. $\bigl((\sqrt\eta\,\mu)^\eta\bigr)^2=(\eta\mu^2)^\eta$.
--
--   In the running-time analysis of the binary search of Theorem 5.2, the Cramer gap therefore satisfies $\lambda^+-\lambda^-\ge1/(\eta\mu^2)^{\eta}$, instead of $1/(\eta\mu)^{2\eta}$. The iteration bound becomes $\lceil\log(\hat\lambda+1)+\eta(\log\eta+2\log\mu)\rceil$ instead of $\lceil\log(\hat\lambda+1)+2\eta(\log\eta+\log\mu)\rceil$. It remains polynomial, and the leading term in $\eta\log\eta$ is halved.
-- source:
--   Strengthening of the determinant bound in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (running time), p. 33

import Mathlib

namespace CarbonPricingTraffic

/-- **A sharper determinant bound for the running-time analysis of Theorem 5.2** (strengthening of
the bound in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, proof of Theorem 5.2, p. 33). If the entries of a real `η × η` matrix satisfy
`|A_{ij}| ≤ μ`, then every column has Euclidean norm at most `√η μ`, and Hadamard's inequality
gives `|det A| ≤ (√η μ)^η = η^{η/2} μ^η`, which improves the bound `(η μ)^η` used in the paper.
Consequently the Cramer gap satisfies `λ⁺ - λ⁻ ≥ 1/(η μ²)^η` instead of `1/(η μ)^{2η}`. -/
theorem theorem_5_2_hadamard_sharp (η : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (A : Matrix (Fin η) (Fin η) ℝ)
    (hA : ∀ i j, |A i j| ≤ μ) :
    |A.det| ≤ (Real.sqrt η * μ) ^ η ∧ (Real.sqrt η * μ) ^ η ≤ ((η : ℝ) * μ) ^ η ∧
    ((Real.sqrt η * μ) ^ η) ^ 2 = ((η : ℝ) * μ ^ 2) ^ η := by sorry

end CarbonPricingTraffic
