-- Prove2me | Theorems.hex_f2.hex_ed.Thm_AgnGaussTomo_pure_reference_infidelity_estimates
-- name    : AgnGaussTomo.pure_reference_infidelity_estimates
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:37:04.002071+00:00
-- url     : https://prove2.me/theorems/f2edc052-dec0-51f5-bd0c-50e462cbcc35
-- title:
--   Range and perturbation of infidelity with a pure reference
-- statement:
--   For any mixed bosonic state ρ and pure state π, the infidelity of ρ with π belongs to [0,1]. For any other pure state σ at trace distance at most r ≥ 0 from π, the infidelity of ρ with σ is at most twice the infidelity of ρ with π plus 8r².
-- source:
--   Auxiliary robustness bound for Theorem 5.1 of Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810. The proof uses the square-root ensemble of a positive trace-class input and the operator norm bound by the nuclear norm.

import Mathlib
import Definitions.hex_91.hex_d0.Def_AgnGaussTomo_infid
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn BosonicResources
open scoped ENNReal

namespace AgnGaussTomo
theorem pure_reference_infidelity_estimates {n : ℕ}
    (ρ π : State (Occupation (Fin n))) (hπ : IsPure π) :
    0 ≤ infid ρ.coefficients π.coefficients ∧ infid ρ.coefficients π.coefficients ≤ 1 ∧
    ∀ (σ : State (Occupation (Fin n))), IsPure σ → ∀ r : ℝ, 0 ≤ r →
      traceDist π.coefficients σ.coefficients ≤ ENNReal.ofReal r →
      infid ρ.coefficients σ.coefficients ≤ 2 * infid ρ.coefficients π.coefficients + 8*r^2 := by sorry
end AgnGaussTomo
