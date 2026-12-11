-- Prove2me | Theorems.hex_f4.hex_ff.Thm_HooftMonopole_energy_hedgehog_eq
-- name    : HooftMonopole.energy_hedgehog_eq
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T20:19:46.003739+00:00
-- url     : https://prove2.me/theorems/f4ffc57f-8d9d-53ea-8fd4-f94929a5dd6b
-- title:
--   The energy of a hedgehog configuration is the reduced radial functional
-- statement:
--   Let $(q,w)$ be a radial monopole for couplings $e,\lambda,F$, so the hedgehog fields $Q_a(x)=x_aq(|x|)$, $W^a_{\ i}(x)=\varepsilon_{iab}x_bw(|x|)$ are smooth with integrable energy density. Then the total static energy equals the reduced one-dimensional functional of eq. (2.9):
--   $$
--   E=\int_{\mathbb R^3}\Big(\tfrac14G^a_{ij}G^a_{ij}+\tfrac12D_iQ_aD_iQ_a+\tfrac18\lambda(Q_aQ_a-F^2)^2\Big)dx
--   =4\pi\int_0^\infty r^2\,\mathcal E_{\mathrm{rad}}(r)\,dr .
--   $$
--
--   This is the identity that turns the three-dimensional variational problem of the paper into a one-dimensional one. The pointwise equality of the densities holds off the origin, and spherical coordinates convert the integral of a radial function into the weighted radial integral with weight $r^2$ and total solid angle $4\pi$. Everything the paper does with the energy — the numerical minimisation over trial functions, the derivation of (2.12)--(2.13), the mass formula (3.3) — is phrased in terms of this reduced functional, so the identity is the bridge between the field theory and the one-dimensional problem.
--
--   **Formalization Note** The pointwise identity is the milestone `HooftMonopole.hedgehog_energyDensity` (whose differentiability hypotheses follow from smoothness of the fields); the change of variables is `MeasureTheory.integral_fun_norm_addHaar` in dimension $3$, where the solid angle is $4\pi$ because $\dim=3$ and the unit ball in $\mathbb R^3$ has volume $4\pi/3$.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 pp. 279-281, eqs. (2.9), (2.12)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem energy_hedgehog_eq (e lam F : ℝ) (q w : ℝ → ℝ) (h : IsRadialMonopole e lam F q w) :
    energy e lam F (hedgehogHiggs q) (hedgehogGauge w) =
      4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * radialEnergyIntegrand e lam F w q r := by sorry

end HooftMonopole
