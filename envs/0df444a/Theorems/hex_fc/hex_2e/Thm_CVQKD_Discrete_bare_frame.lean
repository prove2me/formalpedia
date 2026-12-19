-- Prove2me | Theorems.hex_fc.hex_2e.Thm_CVQKD_Discrete_bare_frame
-- name    : CVQKD.Discrete.bare_frame
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:29.417003+00:00
-- url     : https://prove2.me/theorems/fc2ee367-3668-5a30-b46b-a4822099c5eb
-- title:
--   bare frame (Discrete.Gaussian.Frame)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Frame` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bare_frame`) establishes the following result: The bare discrete frame on Alice's actual occupation space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 10, importing 4 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bare_frame` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bare_frame (L : Levels m →L[ℂ] Levels m) (v : Space (Fin n)) : ∑ r : Words n m, ‖inner ℂ (aliceSample L r) v‖^2 ≤ (‖L‖^2)^n * ‖v‖^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Frame.lean#L21-L51

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ}

theorem CVQKD.Discrete.bare_frame (L : Levels m →L[ℂ] Levels m) (v : Space (Fin n)) :
    ∑ r : Words n m, ‖inner ℂ (aliceSample L r) v‖^2 ≤ (‖L‖^2)^n * ‖v‖^2 := by sorry
