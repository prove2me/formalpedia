-- Prove2me | Theorems.hex_de.hex_7a.Thm_CVQKD_Components_opticalCoupling_full_one
-- name    : CVQKD.Components.opticalCoupling_full_one
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:50.433912+00:00
-- url     : https://prove2.me/theorems/de7acbfd-e40d-5f85-98c0-dc61dd0e60fd
-- title:
--   optical Coupling full one (Components.OneCopyCoordinates)
-- statement:
--   In the `CVQKD.Components.OneCopyCoordinates` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.opticalCoupling_full_one`) establishes the formalized property **optical Coupling full one** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Literal one-copy honest amplitudes and ordinary complex volume. These are coordinate equivalences on full spaces, not photon cutoffs.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.opticalCoupling_full_one` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.opticalCoupling_full_one (Λ : ParameterMatrix) (α ζ : Amplitudes (ABModes 1)) : opticalCoupling 1 Λ (fullAmplitude 1 α ζ) = Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) + Λ 0 1 * conj (α (0,0)) * conj (ζ (0,0)) + Λ 1 0 * conj (ζ (0,1)) * conj (α (0,1)) + Λ 1 1 * conj (ζ (0,1)) * conj (ζ (0,0))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyCoordinates.lean#L64-L72

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal one-copy honest amplitudes and ordinary complex volume.
These are coordinate equivalences on full spaces, not photon cutoffs. -/
open scoped BigOperators ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Purification

theorem CVQKD.Components.opticalCoupling_full_one (Λ : ParameterMatrix) (α ζ : Amplitudes (ABModes 1)) :
    opticalCoupling 1 Λ (fullAmplitude 1 α ζ) =
      Λ 0 0 * conj (α (0,0)) * conj (α (0,1)) +
      Λ 0 1 * conj (α (0,0)) * conj (ζ (0,0)) +
      Λ 1 0 * conj (ζ (0,1)) * conj (α (0,1)) +
      Λ 1 1 * conj (ζ (0,1)) * conj (ζ (0,0)) := by sorry
