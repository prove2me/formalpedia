-- Prove2me | Theorems.hex_f2.hex_11.Thm_FiniteEnergyPlane_enorm_pow_four_le_lintegral_ball
-- name    : FiniteEnergyPlane.enorm_pow_four_le_lintegral_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:23:31.437635+00:00
-- url     : https://prove2.me/theorems/f211709b-cd48-5e55-8380-1d6e1291c81f
-- title:
--   Scale-invariant pointwise bound by L^4 norms on a disc
-- statement:
--   There is a constant $C \ge 0$ with the following property. Let $E$ be a real Banach space, $c \in \mathbb{C}$, $r > 0$, and let $g : \mathbb{C} \to E$ be $C^1$ on the open disc $B(c,r)$. Then for every $z \in B(c,r)$,
--   $$ r^2\,\|g(z)\|^4 \;\le\; C\Big(\int_{B(c,r)} \|g\|^4 \, dA \;+\; r^4 \int_{B(c,r)} \|Dg\|^4 \, dA\Big). $$
--
--   The constant does not depend on $c$, $r$, $g$ or $E$ beyond the choice of $E$. This is the scale-invariant form of the pointwise bound of a $W^{1,4}$ map on a disc in the plane; it is used to bound values and derivatives of maps on discs of varying radius, for example on discs adapted to a weight.
--
--   **Formalization Note.** Lebesgue integrals are `lintegral`s of `‖·‖ₑ ^ 4` over `volume` restricted to `ball c r`; $Dg$ is `fderiv ℝ g`; the inequality is in `ℝ≥0∞`, with $r^2$, $r^4$ and $C$ entering through `ENNReal.ofReal`.
-- source:
--   Standard (Morrey's inequality in the plane, p = 4), e.g. D. Gilbarg, N. Trudinger, Elliptic Partial Differential Equations of Second Order, Springer, Theorem 7.17; used in H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, § 11

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- **Scaled sup bound on a disc in terms of `L⁴` norms.** There is a constant `C` such that for
every disc `B(c, r) ⊂ ℂ`, every `C¹` map `g : ℂ → E` on it and every `z ∈ B(c, r)`,
`r² ‖g z‖⁴ ≤ C (∫_B ‖g‖⁴ + r⁴ ∫_B ‖Dg‖⁴)`. -/
theorem enorm_pow_four_le_lintegral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball c r) →
      ∀ z ∈ ball c r, ENNReal.ofReal (r ^ 2) * ‖g z‖ₑ ^ 4 ≤
        ENNReal.ofReal C * ((∫⁻ y in ball c r, ‖g y‖ₑ ^ 4) +
          ENNReal.ofReal (r ^ 4) * ∫⁻ y in ball c r, ‖fderiv ℝ g y‖ₑ ^ 4) := by
  sorry

end FiniteEnergyPlane
