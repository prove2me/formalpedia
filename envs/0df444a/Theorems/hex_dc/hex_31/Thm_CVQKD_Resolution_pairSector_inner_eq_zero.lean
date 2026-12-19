-- Prove2me | Theorems.hex_dc.hex_31.Thm_CVQKD_Resolution_pairSector_inner_eq_zero
-- name    : CVQKD.Resolution.pairSector_inner_eq_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.214529+00:00
-- url     : https://prove2.me/theorems/dc31e8fa-d160-59e2-a7b4-6bfa8b39ab81
-- title:
--   pair Sector inner eq zero (Resolution.Sectors)
-- statement:
--   In the `CVQKD.Resolution.Sectors` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.pairSector_inner_eq_zero`) establishes the formalized property **pair Sector inner eq zero** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.pairSector_inner_eq_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.pairSector_inner_eq_zero {n k l : ℕ} (hkl : k ≠ l) (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) : inner ℂ u v = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Sectors.lean#L102-L108

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.pairSector_inner_eq_zero {n k l : ℕ} (hkl : k ≠ l)
    (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    inner ℂ u v = 0 := by sorry
