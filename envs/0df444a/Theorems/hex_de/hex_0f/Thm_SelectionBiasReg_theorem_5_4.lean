-- Prove2me | Theorems.hex_de.hex_0f.Thm_SelectionBiasReg_theorem_5_4
-- name    : SelectionBiasReg.theorem_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:03.602969+00:00
-- url     : https://prove2.me/theorems/de0fe492-3596-5f7e-9cee-d72220be648b
-- title:
--   Theorem 5.4 — the Ahn–Powell class satisfies Condition 1 when $\Gamma_\theta$ is nonsingular
-- statement:
--   Fix a measurable instrument map $z:\mathcal X\to\mathbb R^d$ and define $x_\theta,z_\theta,\Gamma_\theta$ as in the paper. The tuples of $\Theta_{AP}$ whose matrix $\Gamma_\theta=E_\theta[p_\theta(X)^2(z(X)-z_\theta(p_\theta(X)))(X-x_\theta(p_\theta(X)))^\top]$ is well-defined and nonsingular form a class satisfying Condition 1.
--
--   Differences from the source:
--   - reading: for each $\theta\in\Theta_{AP}$, $\Gamma_\theta$ is well-defined and nonsingular; then $\Theta_{AP}$ satisfies Condition 1 → Condition 1 for the class of tuples of $\Theta_{AP}$ with $\Gamma_\theta$ well-defined and nonsingular; reason: as a hypothesis on the whole class it never holds (a point-mass covariate law gives $\Gamma_\theta=0$), so the literal theorem is vacuous
--   - generalization: smooth correction function $\lambda_\theta$ (smoothness unspecified) → Borel measurable $\lambda_\theta$; reason: the proof uses no smoothness; every smoothness reading is a special case
--   - encoding: $\Gamma_\theta$ well-defined → $X$, $z(X)$ integrable in the selected population and every entry integrable; reason: no Bochner integral read as $0$
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.4, p. 29

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_1e.hex_46.Def_SelectionBiasReg_AhnPowell

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.4** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Theorem 5.4, p. 29).
Fix a measurable instrument map `z : X → ℝ^d`. For `θ ∈ Θ_AP` let
`x_θ(t) := E_θ[X | p_θ(X) = t, D = 1]`, `z_θ(t) := E_θ[z(X) | p_θ(X) = t, D = 1]` and
`Γ_θ := E_θ[p_θ(X)² (z(X) − z_θ(p_θ(X))) (X − x_θ(p_θ(X)))⊤]`. If `Γ_θ` is well-defined and
nonsingular, then `Θ_AP` satisfies Condition 1.

**Formalization Note.**
* Reading: the hypothesis "for each `θ ∈ Θ_AP`, `Γ_θ` is well-defined and nonsingular" is read per
  tuple, i.e. Condition 1 holds for the class `Θ_AP^Γ` of tuples of `Θ_AP` whose `Γ_θ` is
  well-defined and nonsingular. Read as a hypothesis on the whole class it never holds (a
  point-mass covariate law gives `Γ_θ = 0`), and the theorem would be vacuous.
* Generalization: the paper's "smooth" correction function `λ_θ` (unspecified smoothness) is only
  required to be Borel measurable in `Θ_AP`; the proof uses no smoothness.
* "Well-defined" means the conditional means exist and each entry of the integrand is integrable
  (`APGammaWellDefined`), so no Bochner integral is read as `0`. -/
theorem theorem_5_4 {d : ℕ} (z : Rd d → Rd d) (hz : Measurable z) :
    Condition1 (thetaAPGamma d z) := by sorry

end SelectionBiasReg
