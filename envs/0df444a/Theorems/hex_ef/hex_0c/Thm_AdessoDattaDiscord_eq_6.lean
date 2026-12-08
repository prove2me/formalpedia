-- Prove2me | Theorems.hex_ef.hex_0c.Thm_AdessoDattaDiscord_eq_6
-- name    : AdessoDattaDiscord.eq_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:00.680577+00:00
-- url     : https://prove2.me/theorems/ef0c81c9-f5ce-5056-a995-5be1b61bcbcb
-- title:
--   Eq. (6) — $\mathcal D^{\leftarrow}\to0$ and $\mathcal D^{\rightarrow}\to1$ for the squeezed thermal family as $r,s\to\infty$
-- statement:
--   For $r,s\ge0$ let $\sigma(r,s)$ be the standard form with $a=\cosh2s$, $b=\cosh^2r\cosh2s+\sinh^2r$, $c=-d=\cosh r\sinh2s$. Then $\sigma(r,s)$ is physical, heterodyne detection ($\sigma_0=\mathbb 1$) attains the minimum of $\det\varepsilon$ in both directions, and
--   $$\mathcal D^{\leftarrow}(\sigma)=f[\cosh^2r\cosh2s+\sinh^2r]-f[\cosh^2r+\cosh2s\sinh^2r],$$
--   $$\mathcal D^{\rightarrow}(\sigma)=f[\cosh2s]-f[\cosh^2r+\cosh2s\sinh^2r]+f[\cosh2r].$$
--   As $r,s\to\infty$ jointly, $\mathcal D^{\leftarrow}\to0$ and $\mathcal D^{\rightarrow}\to1$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: 'r, s → ∞' → the joint limit along atTop ×ˢ atTop; reason: both limits hold jointly (no order of limits is specified); the joint limit implies each iterated one
--   - reading: D→: discord 'with the roles of A and B swapped' (p. 2) → gaussianDiscordRev σ = gaussianDiscord of σ with the A and B blocks exchanged; reason: measuring A instead of B is the same quantity on the mode-swapped CM
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (6), p. 3

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix Filter Topology

namespace AdessoDattaDiscord

/-- Eq. (6) (arXiv:1003.4979v2, p. 3). For `r, s ≥ 0` the squeezed thermal CM
`a = cosh 2s`, `b = cosh²r cosh 2s + sinh²r`, `c = −d = cosh r sinh 2s` is physical, heterodyne
detection attains the minimum of `det ε` in both directions, and
`D← = f[cosh²r cosh 2s + sinh²r] − f[cosh²r + cosh 2s sinh²r]`,
`D→ = f[cosh 2s] − f[cosh²r + cosh 2s sinh²r] + f[cosh 2r]`; as `r, s → ∞` jointly, `D← → 0` and
`D→ → 1`. -/
theorem eq_6 :
    (∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      IsPhysical (sigma6 r s) ∧
      (condCM (sigma6 r s) 1).det = EminCM (sigma6 r s) ∧
      (condCM (swapModes (sigma6 r s)) 1).det = EminCM (swapModes (sigma6 r s)) ∧
      gaussianDiscord (sigma6 r s) =
        entropyF (Real.cosh r ^ 2 * Real.cosh (2 * s) + Real.sinh r ^ 2) -
          entropyF (Real.cosh r ^ 2 + Real.cosh (2 * s) * Real.sinh r ^ 2) ∧
      gaussianDiscordRev (sigma6 r s) =
        entropyF (Real.cosh (2 * s)) -
          entropyF (Real.cosh r ^ 2 + Real.cosh (2 * s) * Real.sinh r ^ 2) +
          entropyF (Real.cosh (2 * r))) ∧
    Tendsto (fun p : ℝ × ℝ => gaussianDiscord (sigma6 p.1 p.2)) (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun p : ℝ × ℝ => gaussianDiscordRev (sigma6 p.1 p.2)) (atTop ×ˢ atTop) (𝓝 1) := by sorry

end AdessoDattaDiscord
