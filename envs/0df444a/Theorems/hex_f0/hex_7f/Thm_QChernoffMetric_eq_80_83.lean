-- Prove2me | Theorems.hex_f0.hex_7f.Thm_QChernoffMetric_eq_80_83
-- name    : QChernoffMetric.eq_80_83
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:35.880476+00:00
-- url     : https://prove2.me/theorems/f07f9cdf-68a4-5748-8cd5-12a699564ab5
-- title:
--   Eqs. (80)-(83) — qubit priors $P_{CC}$, $P_{QC}$ and the eigenvalue distributions
-- statement:
--   In Bloch spherical coordinates $(r,\theta,\phi)$, the normalized volume elements of the metrics (74) and (77) are $P_{CC}[\rho(\vec r)]=\frac{\sin\theta}{\pi^2}\frac{r^2}{\sqrt{1-r^2}}$ (80) and $P_{QC}[\rho(\vec r)]=\frac{\sin\theta}{2\pi(\pi-2)}\frac{1-\sqrt{1-r^2}}{\sqrt{1-r^2}}$ (81), $\theta$ the polar angle. The eigenvalues $\lambda_\pm=(1\pm r)/2$ are distributed as $P_{CC}(\lambda_\pm)=\frac4\pi\frac{r^2}{\sqrt{1-r^2}}$ (82) and $P_{QC}(\lambda_\pm)=\frac2{\pi-2}\frac{1-\sqrt{1-r^2}}{\sqrt{1-r^2}}$ (83), the latter agreeing with Sec. V.
--
--   Differences from the source:
--   - reading: "r and θ are the length and the azimuthal angle of the Bloch vector" → θ the polar angle (sphMap (r, θ, φ) = (r sin θ cos φ, r sin θ sin φ, r cos θ)); reason: the densities carry sin θ and dΩ² = dθ² + sin²θ dφ², so θ is the polar angle (notation slip)
--   - encoding: P[ρ(θ)] Πdθ = dV/∫dV, dV = √det g Πdθ → √det(Gram matrix of the pulled-back metric in (r, θ, φ)) divided by its integral over (0,1) × (0,π) × (0,2π); reason: the paper's definition (p. 10)
--   - encoding: "the latter agrees with our results in Sec. V" → (83) at r equals ½P((1+r)/2, (1−r)/2) + ½P((1−r)/2, (1+r)/2) with P the d = 2 prior (58) (normalized by the simplex integral C₂); reason: the density of r = |λ₁ − λ₂| when λ₁ has density P(λ₁, 1 − λ₁) on [0, 1]
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eqs. (80)-(83), p. 13

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit
import Definitions.hex_1f.hex_4d.Def_QChernoffMetric_Prior

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (80)-(83)** — qubit priors (arXiv:0708.2343v2, p. 13). In Bloch spherical coordinates
`x = (r, θ, φ) ∈ (0,1) × (0,π) × (0,2π)` (`θ` the polar angle):
(i) the normalized volume densities `√det g / ∫ √det g` of the local metric (74) and of the quantum
Chernoff metric (77) are
`P_CC = (sin θ/π²) r²/√(1 − r²)` (80) and `P_QC = (sin θ/(2π(π − 2))) (1 − √(1 − r²))/√(1 − r²)` (81);
(ii) integrating out the angles, the density of `r` (equivalently of the eigenvalues
`λ± = (1 ± r)/2`) is `(4/π) r²/√(1 − r²)` (82), resp. `(2/(π − 2))(1 − √(1 − r²))/√(1 − r²)` (83);
(iii) (83) agrees with the `d = 2` eigenvalue prior (58) of Sec. V transported to `r = |λ₁ − λ₂|`. -/
theorem eq_80_83 :
    (∀ x ∈ sphBox,
      Real.sqrt (sphGram gCC x).det / (∫ y in sphBox, Real.sqrt (sphGram gCC y).det) =
          Real.sin (x 1) / Real.pi ^ 2 * (x 0 ^ 2 / Real.sqrt (1 - x 0 ^ 2)) ∧
        Real.sqrt (sphGram gQC x).det / (∫ y in sphBox, Real.sqrt (sphGram gQC y).det) =
          Real.sin (x 1) / (2 * Real.pi * (Real.pi - 2)) *
            ((1 - Real.sqrt (1 - x 0 ^ 2)) / Real.sqrt (1 - x 0 ^ 2))) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ θ in Set.Ioo 0 Real.pi, ∫ _φ in Set.Ioo 0 (2 * Real.pi),
          Real.sin θ / Real.pi ^ 2 * (r ^ 2 / Real.sqrt (1 - r ^ 2))) =
        4 / Real.pi * (r ^ 2 / Real.sqrt (1 - r ^ 2)) ∧
      (∫ θ in Set.Ioo 0 Real.pi, ∫ _φ in Set.Ioo 0 (2 * Real.pi),
          Real.sin θ / (2 * Real.pi * (Real.pi - 2)) *
            ((1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2))) =
        2 / (Real.pi - 2) * ((1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2))) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      2 / (Real.pi - 2) * ((1 - Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2)) =
        priorP ![(1 + r) / 2, (1 - r) / 2] / 2 + priorP ![(1 - r) / 2, (1 + r) / 2] / 2) := by sorry

end QChernoffMetric
