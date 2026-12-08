-- Prove2me | Theorems.hex_fb.hex_9c.Thm_HarrowThesis_QuantumTypes_eq_6_21
-- name    : HarrowThesis.QuantumTypes.eq_6_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:15:02.938164+00:00
-- url     : https://prove2.me/theorems/fb9cb63c-eda7-5bd8-b49e-3ca9e9d405f0
-- title:
--   Eq. (6.21): $\Pi_\lambda\rho^{\otimes n}=\rho^{\otimes n}\Pi_\lambda=\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\le r^\lambda\Pi_\lambda=\exp[-n(H(\bar\lambda)+D(\bar\lambda\|r))]\Pi_\lambda$
-- statement:
--   Let $\rho$ be a $d\times d$ density matrix with eigenvalues $r_1\ge\cdots\ge r_d$ ($r=\operatorname{spec}\rho$), $n\ge1$ and $\lambda\in\mathcal I_{d,n}$. Then
--   $$\Pi_\lambda\rho^{\otimes n}=\rho^{\otimes n}\Pi_\lambda=\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\le r^\lambda\Pi_\lambda=\exp[-n(H(\bar\lambda)+D(\bar\lambda\|r))]\Pi_\lambda,$$
--   where $\le$ is the operator (Loewner) order, $r^\lambda=r_1^{\lambda_1}\cdots r_d^{\lambda_d}$ ($0^0=1$), $\bar\lambda=\lambda/n$, $\exp$ is base 2 and $\exp(-\infty)=0$.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: ρ a d × d density matrix with eigenvalues r₁ ≥ ⋯ ≥ r_d (r = spec ρ) → IsSpectrumOf ρ r: r sorted probability vector and ρ = U diag(r) U* with U unitary; reason: the spectral theorem; every density matrix has exactly one such r
--   - encoding: exp(−nD) with D = +∞ when some letter of positive weight has probability 0 → expNegMul n D = 0 when D = ⊤ (EReal-valued D, real or ⊤); reason: Lean convention for exp(−∞) = 0; same value on every instance
--   - encoding: operator inequality A ≤ B → (B − A).PosSemidef; reason: the Loewner order; same instances
--   - encoding: operator equality r^λ Π_λ = exp[−n(H(λ̄) + D(λ̄‖r))] Π_λ → scalar equality rowPow r λ = expNegMul n (H(λ̄) + D(λ̄‖r)) (sum in EReal); reason: Π_λ ≠ 0 for λ ∈ I_{d,n}, so the operator and scalar equalities are equivalent
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.21), p. 129

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix ComplexOrder

namespace HarrowThesis.QuantumTypes

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.21), p. 129 (§6.2): let `ρ` be a `d × d` density
matrix with eigenvalues `r₁ ≥ ⋯ ≥ r_d` (`r = spec ρ`), `n ≥ 1` and `λ ∈ I_{d,n}`. Then
`Π_λ ρ^{⊗n} = ρ^{⊗n} Π_λ = Π_λ ρ^{⊗n} Π_λ ≤ r^λ Π_λ = exp[−n(H(λ̄) + D(λ̄‖r))] Π_λ`
(operator order), with `r^λ = r₁^{λ₁}⋯r_d^{λ_d}`, `exp` base 2 and `exp(−∞) = 0`. -/
theorem eq_6_21 {d n : ℕ} (hn : 0 < n) (lam : Partition d n)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ) (hr : IsSpectrumOf ρ r) :
    isotypicProjector lam * piKron n ρ = piKron n ρ * isotypicProjector lam ∧
      piKron n ρ * isotypicProjector lam =
        isotypicProjector lam * piKron n ρ * isotypicProjector lam ∧
      ((rowPow r lam : ℂ) • isotypicProjector lam -
          isotypicProjector lam * piKron n ρ * isotypicProjector lam).PosSemidef ∧
      rowPow r lam =
        expNegMul n ((shannonEntropy (youngFrac lam) : EReal) + relEntropy (youngFrac lam) r) := by sorry

end HarrowThesis.QuantumTypes
