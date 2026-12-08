-- Prove2me | Theorems.hex_df.hex_2b.Thm_AdessoDattaDiscord_separable_bound
-- name    : AdessoDattaDiscord.separable_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:40.567547+00:00
-- url     : https://prove2.me/theorems/df2b0acf-489b-5af7-92fe-1e1cbca2e704
-- title:
--   Separable discord bound (p. 3): $\mathcal D^{\leftarrow}(\sigma^{sep})\le\frac{b-1}{2}\log\frac{b+1}{b-1}\le1$, both tight (corrected: saturating family $c=d=\sqrt{(a-1)(b-1)}$)
-- statement:
--   Let $\mathrm{sepBound}(b)=\frac{b-1}{2}\log\frac{b+1}{b-1}$.
--
--   1. Every physical separable two-mode CM satisfies $\mathcal D^{\leftarrow}(\sigma)\le\mathrm{sepBound}(b)$ with $b=\sqrt{\det\beta}$.
--   2. $\mathrm{sepBound}(b)\le1$ for every $b\ge1$.
--   3. For every $b>1$, the separable squeezed thermal CMs $\mathrm{std}(a,b,c,c)$ with $c=\sqrt{(a-1)(b-1)}$ (maximal $C=1+ab-a-b$, maximal asymmetry as $a\to\infty$) are physical and separable for all $a\ge1$, and their discord tends to $\mathrm{sepBound}(b)$ as $a\to\infty$; so $\mathrm{sepBound}(b)$ is the supremum of $\mathcal D^{\leftarrow}$ over separable CMs with $\det\beta=b^2$.
--   4. $\mathrm{sepBound}(b)\to1$ as $b\to\infty$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: entangled / separable two-mode Gaussian state → IsEntangled σ :⇔ ν̃₋ < 1, IsSeparable σ :⇔ ν̃₋ ≥ 1, ν̃₋ computed from the invariants with C ↦ −C; reason: the paper's own criterion on p. 2 (Simon [15]); no convex-hull separability predicate is used
--   - correction: saturating family 'c = d = 1 + ab − a − b, a → ∞' → c = d = √((a − 1)(b − 1)), i.e. C = cd = 1 + ab − a − b; reason: typo: App. B (p. 5) puts the maximum at C = 1 − √A − √B + √AB and evaluates D(a², b², 1 − a − b + ab, (a + b − 1)²); with C = cd = c² this is c = √((a − 1)(b − 1)); for c = d the separability boundary is c² = (a − 1)(b − 1); excluded cases: none
--   - encoding: the bound at b = 1 (0/0 inside the logarithm) → sepBound 1 = 0 by Lean's x/0 = 0 and log 0 = 0; reason: 0 is the limit b → 1⁺ and the discord of a separable CM with det β = 1 (a product CM)
--   - reading: 'The first inequality is saturated by …, a → ∞'; 'The second bound is reached for b → ∞' → Tendsto of the discord of the family as a → ∞ (b > 1 fixed) and of sepBound as b → ∞; reason: saturation is a limit, not attainment, as the paper's a → ∞ and b → ∞ indicate
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Separable discord bound (p. 3), p. 3

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix Filter Topology

namespace AdessoDattaDiscord

/-- Separable discord bound (arXiv:1003.4979v2, p. 3; corrected saturating family). With
`b = √det β` and `sepBound b = [(b − 1)/2] log[(b + 1)/(b − 1)]`: (i) every physical separable
two-mode CM has `D←(σ) ≤ sepBound b`; (ii) `sepBound b ≤ 1` for `b ≥ 1`; (iii) for `b > 1` the
separable squeezed thermal CMs `c = d = √((a − 1)(b − 1))` (`C = 1 + ab − a − b`) are physical and
separable, and their discord tends to `sepBound b` as `a → ∞`; (iv) `sepBound b → 1` as `b → ∞`. -/
theorem separable_bound :
    (∀ σ : CM 2, IsPhysical σ → IsSeparable σ →
      gaussianDiscord σ ≤ sepBound (Real.sqrt (invB σ))) ∧
    (∀ b : ℝ, 1 ≤ b → sepBound b ≤ 1) ∧
    (∀ b : ℝ, 1 < b →
      (∀ a : ℝ, 1 ≤ a →
        IsPhysical (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) ∧
        IsSeparable (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1))))) ∧
      Tendsto (fun a : ℝ =>
          gaussianDiscord (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))))
        atTop (𝓝 (sepBound b))) ∧
    Tendsto sepBound atTop (𝓝 1) := by sorry

end AdessoDattaDiscord
