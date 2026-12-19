-- Prove2me | Theorems.hex_fa.hex_11.Thm_CVQKD_Resolution_span_coherentSector_matrixBall_eq_pairSector
-- name    : CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:10.31464+00:00
-- url     : https://prove2.me/theorems/fa11bd7b-6750-5795-b787-e7f0acd87958
-- title:
--   span coherent Sector matrix Ball eq pair Sector (Resolution.SectorSpan)
-- statement:
--   In the `CVQKD.Resolution.SectorSpan` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector`) establishes the formalized property **span coherent Sector matrix Ball eq pair Sector** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector (n k : ℕ) : Submodule.span ℂ {v : PhysicalSpace n | ∃ A ∈ matrixBall, v = coherentSector n k A} = pairSector n k`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/SectorSpan.lean#L111-L135

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.span_coherentSector_matrixBall_eq_pairSector (n k : ℕ) :
    Submodule.span ℂ {v : PhysicalSpace n | ∃ A ∈ matrixBall, v = coherentSector n k A} =
      pairSector n k := by sorry
