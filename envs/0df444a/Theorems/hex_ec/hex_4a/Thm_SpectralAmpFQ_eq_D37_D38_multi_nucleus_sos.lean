-- Prove2me | Theorems.hex_ec.hex_4a.Thm_SpectralAmpFQ_eq_D37_D38_multi_nucleus_sos
-- name    : SpectralAmpFQ.eq_D37_D38_multi_nucleus_sos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:37.01519+00:00
-- url     : https://prove2.me/theorems/ec4a930e-ee5a-5b11-b4dc-22bfdc948894
-- title:
--   Eqs. (D37)-(D38): multi-nucleus SOS of $T+U$ with $\beta^{(1)}=|G_0|\frac{32\pi^2}{\Omega^2}\sum_\nu\|k_\nu\|^{-6}\sum_\ell\zeta_\ell^2/w_\ell$ (corrected: sign of $A_{\ell,\nu,w}$ in (D34))
-- statement:
--   One electron and $L$ nuclei. For every odd $N^{1/3}$, $\Omega>0$, real charges $\zeta_\ell$, positions $R_\ell$ and positive weights $w_\ell$ with $\sum_\ell w_\ell=1$, take the sign-corrected $A_{\ell,\nu,w}=\sqrt{w_\ell/|G_0|}\,T_w+\sqrt{|G_0|/w_\ell}\,U_{\ell,\nu,w}$. Then
--   $$\sum_{\ell=1}^L\sum_{w}\sum_{\nu\in G_0}A_{\ell,\nu,w}^\dagger A_{\ell,\nu,w}+\sum_{\ell=1}^L\sum_{\nu\in G_0}Y_{\ell,\nu}^\dagger Y_{\ell,\nu}=H^{(1)}+\beta^{(1)}\mathbb I,\qquad\beta^{(1)}=|G_0|\frac{32\pi^2}{\Omega^2}\sum_{\nu\in G_0}\frac1{\|k_\nu\|^6}\sum_{\ell=1}^L\frac{\zeta_\ell^2}{w_\ell}.$$
--   Here $H^{(1)}=T^{(1)}+U^{(1)}$ with the phase $e^{-ik_\nu\cdot R_\ell}$ of (D33). With the printed sign of (D34) the left side is $T^{(1)}-U^{(1)}+\beta^{(1)}\mathbb I$.
--
--   Differences from the source:
--   - correction: (D34) A_{ℓ,ν,w} = √(w_ℓ/|G₀|)T_w − √(|G₀|/w_ℓ)U_{ℓ,ν,w}, and (D37) with H^{(1)} → A_{ℓ,ν,w} = √(w_ℓ/|G₀|)T_w + √(|G₀|/w_ℓ)U_{ℓ,ν,w}; β^{(1)} unchanged; reason: same cause as Eqs. (D29)-(D30): the cross terms give +U^{(1)}; with the printed sign the left side is T^{(1)} − U^{(1)} + β^{(1)}I; counterexample to the printed statement: N^{1/3} = 3, Ω = 2.7, ζ = (1, 2), w = (1/2, 1/2), R₁ = (0.1, 0.3, −0.2), R₂ = (0.5, −0.4, 0.7), max-entry residual 0.92 (corrected: 3·10^{-13}); excluded cases: none
--   - generalization: nuclear charges ζ_ℓ > 0 → ζ_ℓ any real; reason: the identity uses only ζ_ℓ real; specializes to positive charges
-- source:
--   arXiv:2607.15358v1, Eqs. (D37)-(D38) (multi-nucleus SOS of T + U, Appendix D.2), p. 36

import Mathlib
import Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (D37)-(D38) (arXiv:2607.15358v1, Appendix D.2, p. 36), single electron, `L` nuclei,
sign-corrected. For every odd `N^{1/3}`, `Ω > 0`, charges `ζ_ℓ`, positions `R_ℓ` and positive
weights `w_ℓ` with `Σ_ℓ w_ℓ = 1`, with `A_{ℓ,ν,w} = √(w_ℓ/|G₀|) T_w + √(|G₀|/w_ℓ) U_{ℓ,ν,w}`
(printed (D34) has `-`):
`Σ_ℓ Σ_w Σ_ν A_{ℓ,ν,w}† A_{ℓ,ν,w} + Σ_ℓ Σ_ν Y_{ℓ,ν}† Y_{ℓ,ν} = H^{(1)} + β^{(1)} I`,
`β^{(1)} = |G₀| (32π²/Ω²) Σ_ν ‖k_ν‖⁻⁶ Σ_ℓ ζ_ℓ²/w_ℓ`. -/
theorem eq_D37_D38_multi_nucleus_sos (n : ℕ) (hn : Odd n) (Ω : ℝ) (hΩ : 0 < Ω) (L : ℕ)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (wt : Fin L → ℝ) (hwt : ∀ ℓ, 0 < wt ℓ)
    (hsum : ∑ ℓ, wt ℓ = 1) :
    (∑ ℓ, ∑ w : Fin 3, ∑ ν ∈ gridG0 n, (Alvw n Ω ζ R wt ℓ ν w)ᴴ * Alvw n Ω ζ R wt ℓ ν w)
        + (∑ ℓ, ∑ ν ∈ gridG0 n, (Ylnu n Ω ζ wt ℓ ν)ᴴ * Ylnu n Ω ζ wt ℓ ν) =
      H1 n Ω ζ R + ((beta1 n Ω ζ wt : ℝ) : ℂ) • (1 : Matrix ↥(gridG n) ↥(gridG n) ℂ) := by sorry

end SpectralAmpFQ
