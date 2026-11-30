-- Prove2me | Theorems.hex_fe.hex_43.Thm_LCAntiConc_isotropic_smoothed_projection_moments
-- name    : LCAntiConc.isotropic_smoothed_projection_moments
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T12:31:10.286129+00:00
-- url     : https://prove2.me/theorems/fe43af3c-d6f3-5b8d-a623-2f30669841c6
-- title:
--   Mean and variance of a Gaussian-smoothed isotropic projection
-- statement:
--   Let $X$ have any centered isotropic probability law on $\mathbb R^d$, and let $G$ be an independent standard Gaussian. For every $c$ with $\|c\|\le1$, the variable
--   $$Z=\langle c,X\rangle+\sqrt{1-\|c\|^2}\,G$$
--   has a probability law with finite second moment, mean zero and second moment one. The conclusion includes the case $\|c\|=1$, where the Gaussian term vanishes.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission, proof of Lemma 4.13 (integral bound), manuscript p. 30, PDF p. 32, sha256 7164444e9fa51f247fa845009f69b75f9250de4aba889eb2a34db4b7d8657892. Formalizes the normalization of the smoothed scalar used there, with the platform's exact isotropy convention.

import Mathlib
import Definitions.hex_46.hex_d9.Def_LCAntiConc_IsIsotropic
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LCAntiConc

theorem isotropic_smoothed_projection_moments {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : IsIsotropic μ)
    (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ ≤ 1) :
    let Z := fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      inner ℝ c p.1 + Real.sqrt (1 - ‖c‖ ^ 2) * p.2
    let ν := (μ.prod (gaussianReal 0 1)).map Z
    IsProbabilityMeasure ν ∧ MemLp (fun t : ℝ => t) 2 ν ∧ Integrable (fun t : ℝ => t) ν ∧
      (∫ t, t ∂ν) = 0 ∧ (∫ t, t ^ 2 ∂ν) = 1 := by sorry
end LCAntiConc
