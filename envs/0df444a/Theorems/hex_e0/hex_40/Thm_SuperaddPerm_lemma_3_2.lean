-- Prove2me | Theorems.hex_e0.hex_40.Thm_SuperaddPerm_lemma_3_2
-- name    : SuperaddPerm.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:20.005684+00:00
-- url     : https://prove2.me/theorems/e0406c50-5be6-5473-aeab-14282e0d1eff
-- title:
--   Lemma 3.2 — rectangle trace identity for the clock phases $R_{\alpha,\beta}=Z_\ell^{\kappa(\alpha)\mu(\beta)}$
-- statement:
--   Let $k,m\ge2$, $\ell=(k^2-1)(m^2-1)+1$ and $R_{\alpha,\beta}=Z_\ell^{\kappa(\alpha)\mu(\beta)}$. For $\alpha_0,\alpha_1\in A_k$ and $\beta_0,\beta_1\in B_m$,
--
--   $$\operatorname{tr}_\ell(R_{\alpha_1,\beta_0}R^*_{\alpha_1,\beta_1}R_{\alpha_0,\beta_1}R^*_{\alpha_0,\beta_0})=1_{\{\alpha_0=\alpha_1\text{ or }\beta_0=\beta_1\}}\qquad(115)$$
--
--   and, equivalently, this normalized trace is $0$ whenever $\alpha_0\ne\alpha_1$ and $\beta_0\ne\beta_1$ (116).
--
--   Differences from the source:
--   - encoding: ℤ_k, ℤ_m; κ(α) = a + kb, µ(β) = c + md → Fin k, Fin m; a, b, c, d their values in {0, …, k−1}, {0, …, m−1}; reason: the paper's representatives; same matrices
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Lemma 3.2, p. 19

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Lemma 3.2 (Rectangle trace identity), arXiv:2608.25961v2, p. 19. For the clock phase unitaries
`R_{α,β} = Z_ℓ^{κ(α) µ(β)}`, `ℓ = (k² − 1)(m² − 1) + 1`, and all `α₀, α₁ ∈ A_k`, `β₀, β₁ ∈ B_m`:
`tr_ℓ(R_{α₁,β₀} R*_{α₁,β₁} R_{α₀,β₁} R*_{α₀,β₀}) = 1_{α₀ = α₁ or β₀ = β₁}` (115); equivalently the
normalized trace vanishes whenever `α₀ ≠ α₁` and `β₀ ≠ β₁` (116). -/
theorem lemma_3_2 (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    RectangleIdentity (clockR k m) ∧
    ∀ (α₀ α₁ : Ak k) (β₀ β₁ : Bm m), α₀ ≠ α₁ → β₀ ≠ β₁ →
      ntr (clockR k m (α₁, β₀) * star (clockR k m (α₁, β₁)) * clockR k m (α₀, β₁) *
        star (clockR k m (α₀, β₀))) = 0 := by sorry

end SuperaddPerm
