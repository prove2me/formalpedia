-- Prove2me | Theorems.hex_de.hex_c4.Thm_MFIrrev_Equilibrium_sigSq_functional
-- name    : MFIrrev.Equilibrium.sigSq_functional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:36:11.789063+00:00
-- url     : https://prove2.me/theorems/dec40067-554e-5434-a880-d4118a28b339
-- title:
--   $\int\sigma^2_{\varepsilon_u}du$ is a shift-compatible measurable functional of the chain path
-- statement:
--   Work in the regime-switching setting of Section 2 and write $\Sigma_t=\int_0^t\sigma^2_{\varepsilon_u}\,du$ for the integrated squared volatility appearing in the explicit solution (4.14) of $\bar X$. Equip the path space $\{1,2\}^{[0,\infty)}$ with the product $\sigma$-algebra.
--
--   **Claim.** There is a measurable map $\mathcal S:\{1,2\}^{[0,\infty)}\to\mathbb R^{[0,\infty)}$ such that for every sample point $\omega$ and all $s,r\ge0$,
--
--   $$\Sigma_{s+r}(\omega)-\Sigma_s(\omega)=\mathcal S\big((\varepsilon_{s+u}(\omega))_{u\ge0}\big)(r).$$
--
--   Integrals along a path are in general not measurable functions of the path for the product $\sigma$-algebra on an uncountable product. The point here is that, for the right-continuous chain paths with finitely many jumps on bounded intervals, $\Sigma$ is a measurable functional of the chain path that is compatible with time shifts. Together with the corresponding statement for the stochastic integral $\int\sigma_\varepsilon\,dB$, it expresses $\bar X_{s+r}/\bar X_s$ as a fixed measurable functional of the shifted driving paths: the flow property used in the dynamic programming principle for (4.13).
--
--   **Formalization Note** The identity holds for every $\omega$ (not only almost surely), because the path regularity of the chain is part of the setting.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) (explicit solution of X̄ involving ∫σ²_{ε_s}ds) and Appendix A, proof of Proposition 4.2

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem sigSq_functional (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ SF : (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable SF ∧
      ∀ (ω : Ω) (s r : ℝ≥0), sigSqInt m S (s + r) ω - sigSqInt m S s ω =
        SF (fun u => S.ε (s + u) ω) r := by sorry
end MFIrrev.Equilibrium
