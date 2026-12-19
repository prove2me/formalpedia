-- Prove2me | Theorems.hex_ec.hex_27.Thm_CVQKD_Discrete_integrated_frame
-- name    : CVQKD.Discrete.integrated_frame
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:37.137334+00:00
-- url     : https://prove2.me/theorems/ec27b59d-c475-50bc-9c99-1e4d78ff3d11
-- title:
--   integrated frame (Discrete.Assembly.Rotate)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Rotate` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.integrated_frame`) establishes the following result: The different rotations disappear by a separate change of variables in each flag, after which the trace effects sum to the identity.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 13, importing 8 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.integrated_frame` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.integrated_frame (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n) (A : Outcome n → Space (Fin n) →L[ℂ] H) (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) : (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) ≤ ENNReal.ofReal ((‖L‖^2)^n) * ∫⁻ y, ∑' i, mass (A y (d i))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Rotate.lean#L23-L46

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem CVQKD.Discrete.integrated_frame (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) (A : Outcome n → Space (Fin n) →L[ℂ] H)
    (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) A r y))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∫⁻ y, ∑' i, mass (A y (d i)) := by sorry
