-- Prove2me | Theorems.hex_ed.hex_d0.Thm_SpectralAmpFQ_eq_47_lambda_eff_geometric_mean
-- name    : SpectralAmpFQ.eq_47_lambda_eff_geometric_mean
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.787013+00:00
-- url     : https://prove2.me/theorems/edd0715f-bb54-5cac-938c-61069c265cec
-- title:
--   Eq. (47): $\lambda_{\mathrm{eff}}\le\sqrt{\lambda_{\mathrm{SOS}}(\beta+E_0)}$
-- statement:
--   Let $N^{1/3}=2^{n_p}-1$, $\Omega>0$, and take any nuclei (real charges $\zeta_\ell$, positions $R_\ell$). Let $E_0$ be at or above the ground-state energy of $H$, i.e. some normalized state $\psi$ has $\langle\psi|H|\psi\rangle\le E_0$. Then, with $E_{\mathrm{gap}}=E_0+\beta$ and $Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell$,
--   $$\lambda_{\mathrm{eff}}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}\le\sqrt{\lambda_{\mathrm{SOS}}(\beta+E_0)}.$$
--
--   Differences from the source:
--   - generalization: E₀ the ground-state energy of the η electrons (fermionic sector) → any real E₀ such that some normalized vector ψ of the full register space has Re⟨ψ|H|ψ⟩ ≤ E₀ (AboveGround, i.e. E₀ ≥ λ_min(H)); reason: the fermionic ground state is such a ψ, so the paper’s E₀ is included; avoids building the antisymmetrizer
--   - generalization: nuclear charges ζ_ℓ > 0 → ζ_ℓ any real; reason: E_gap ≥ 0 follows from Eq. (26), which holds for real charges; specializes to positive charges
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eq. (47) (λeff ≤ √(λSOS(β+E0))), p. 8

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (47) (arXiv:2607.15358v1, p. 8). For `N^{1/3} = 2^{n_p} - 1`, `Ω > 0`, any nuclei and
every energy `E₀` at or above the ground-state energy of `H` (some normalized state has energy
`≤ E₀`), `λ_eff = √((λ_SOS - E_gap) E_gap) ≤ √(λ_SOS (β + E₀))`, `E_gap = E₀ + β`. -/
theorem eq_47_lambda_eff_geometric_mean (η np L : ℕ) (hnp : 1 ≤ np) (Ω : ℝ) (hΩ : 0 < Ω)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (E₀ : ℝ)
    (hE₀ : AboveGround (Ham η (npGrid np) Ω ζ R) E₀) :
    lamEff (lamSOS η np Ω (∑ ℓ, ζ ℓ)) (E₀ + shiftBeta η (npGrid np) Ω ζ R) ≤
      Real.sqrt (lamSOS η np Ω (∑ ℓ, ζ ℓ) * (shiftBeta η (npGrid np) Ω ζ R + E₀)) := by sorry

end SpectralAmpFQ
