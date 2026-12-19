-- Prove2me | Theorems.hex_fb.hex_71.Thm_CVQKD_Components_actualAliceGivenBob_kernel_from_AB
-- name    : CVQKD.Components.actualAliceGivenBob_kernel_from_AB
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:04.440833+00:00
-- url     : https://prove2.me/theorems/fb71bf88-883e-5243-b7ff-26de8f362e12
-- title:
--   actual Alice Given Bob kernel from AB (Components.OneCopyConditional)
-- statement:
--   In the `CVQKD.Components.OneCopyConditional` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.actualAliceGivenBob_kernel_from_AB`) establishes the following result: Full conditional kernel obtained by partial optical bras of the actual pure vector.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 11 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.actualAliceGivenBob_kernel_from_AB` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.actualAliceGivenBob_kernel_from_AB (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) : inner ℂ (opticalCoherent α) (operator (actualAliceGivenBob Λ y) (opticalCoherent β)) = ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) * actualABKernel Λ (packOneCopyAB α (conjugateOneCopyOutcome y)) (packOneCopyAB β (conjugateOneCopyOutcome y))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditional.lean#L80-L97

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.actualAliceGivenBob_kernel_from_AB (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    inner ℂ (opticalCoherent α) (operator (actualAliceGivenBob Λ y) (opticalCoherent β)) =
      ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) *
        actualABKernel Λ (packOneCopyAB α (conjugateOneCopyOutcome y))
          (packOneCopyAB β (conjugateOneCopyOutcome y)) := by sorry
