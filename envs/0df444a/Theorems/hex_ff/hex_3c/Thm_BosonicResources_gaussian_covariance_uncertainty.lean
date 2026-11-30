-- Prove2me | Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
-- name    : BosonicResources.gaussian_covariance_uncertainty
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T19:04:17.055279+00:00
-- url     : https://prove2.me/theorems/ff3c127a-d390-489d-8a42-15dd12d51020
-- title:
--   Quantum uncertainty for a physical Gaussian covariance
-- statement:
--   Every physical continuous-variable n-mode Gaussian density operator with covariance S, in the grouped convention with vacuum covariance one half of the identity, satisfies the Robertson–Schrödinger relation S ≥ (1/4) Ωᵀ S⁻¹ Ω, where Ω is the canonical symplectic form.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, arXiv:2603.18136, Section 2, valid covariance condition; Schur complement of S+iΩ/2 ≥ 0. Used in the adaptive unsqueezing stage of Appendix B.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn
open scoped Matrix

namespace BosonicResources

/-- The Gaussian uncertainty relation in Schur complement form. -/
theorem gaussian_covariance_uncertainty {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hg : IsGaussianState ρ μ S) :
    let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
    (S - (1/4:ℝ) • (Ωᵀ * S⁻¹ * Ω)).PosSemidef := by sorry

end BosonicResources
