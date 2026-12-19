-- Prove2me | Theorems.hex_e9.hex_54.Thm_CVQKD_Energy_integral_opticalDensity_trace
-- name    : CVQKD.Energy.integral_opticalDensity_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:15.741189+00:00
-- url     : https://prove2.me/theorems/e954978e-dd2c-5a9f-b056-500f5d54a128
-- title:
--   integral optical Density trace (Energy.OpticalDensity)
-- statement:
--   In the `CVQKD.Energy.OpticalDensity` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Energy.integral_opticalDensity_trace`) establishes the formalized property **integral optical Density trace** within the energy-test bounds and moment controls for continuous-variable optical signals framework.
--
--   Module context: Generic finite-mode optical output fields, with arbitrary separable Eve. The actual optical bra and its full retained resolution are reused. Weighted fields use ordinary volume and the fixed coefficient from Energy.Definitions.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integral_opticalDensity_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Energy.integral_opticalDensity_trace {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) : (∫ α, realTrace (opticalDensity ρ α) ∂opticalMeasure M) = realTrace ρ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/OpticalDensity.lean#L77-L86

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem CVQKD.Energy.integral_opticalDensity_trace
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫ α, realTrace (opticalDensity ρ α) ∂opticalMeasure M) = realTrace ρ := by sorry
