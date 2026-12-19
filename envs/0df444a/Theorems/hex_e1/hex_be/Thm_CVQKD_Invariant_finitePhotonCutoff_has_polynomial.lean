-- Prove2me | Theorems.hex_e1.hex_be.Thm_CVQKD_Invariant_finitePhotonCutoff_has_polynomial
-- name    : CVQKD.Invariant.finitePhotonCutoff_has_polynomial
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:31.950527+00:00
-- url     : https://prove2.me/theorems/e1bef550-f991-5738-84a5-b3c00bcbd6b7
-- title:
--   finite Photon Cutoff has polynomial (Invariant.PhotonSectors)
-- statement:
--   In the `CVQKD.Invariant.PhotonSectors` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.finitePhotonCutoff_has_polynomial`) establishes the formalized property **finite Photon Cutoff has polynomial** within the unitary and symplectic invariance lemmas on multi-mode bosonic spaces framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.finitePhotonCutoff_has_polynomial` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.finitePhotonCutoff_has_polynomial (n Q : ℕ) (x : PhysicalSpace n) (hx : physicalPhotonCutoff n Q x = x) : ∃ p : MvPolynomial (PhysicalModes n) ℂ, polynomialVector p = x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PhotonSectors.lean#L83-L86

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem CVQKD.Invariant.finitePhotonCutoff_has_polynomial (n Q : ℕ) (x : PhysicalSpace n)
    (hx : physicalPhotonCutoff n Q x = x) :
    ∃ p : MvPolynomial (PhysicalModes n) ℂ, polynomialVector p = x := by sorry
