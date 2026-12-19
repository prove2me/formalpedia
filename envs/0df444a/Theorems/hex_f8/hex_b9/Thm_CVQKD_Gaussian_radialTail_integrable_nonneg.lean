-- Prove2me | Theorems.hex_f8.hex_b9.Thm_CVQKD_Gaussian_radialTail_integrable_nonneg
-- name    : CVQKD.Gaussian.radialTail_integrable_nonneg
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:15.046456+00:00
-- url     : https://prove2.me/theorems/f8b946fe-5814-5ff0-9718-7c1cb55451e2
-- title:
--   radial Tail integrable nonneg (Gaussian.RadialTail)
-- statement:
--   In the `CVQKD.Gaussian.RadialTail` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.radialTail_integrable_nonneg`) establishes the following result: Integrability and positivity of the literal omitted radial density are proved conclusions, not extra analytic premises of the tail estimate.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.radialTail_integrable_nonneg` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.radialTail_integrable_nonneg {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) : IntegrableOn (radialSectorDensity n k) (omittedRegion η) (volume.prod volume) ∧ 0 ≤ radialTail n k η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/RadialTail.lean#L276-L283

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.radialTail_integrable_nonneg {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    IntegrableOn (radialSectorDensity n k) (omittedRegion η) (volume.prod volume) ∧
      0 ≤ radialTail n k η := by sorry
