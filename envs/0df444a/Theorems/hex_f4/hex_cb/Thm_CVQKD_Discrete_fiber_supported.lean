-- Prove2me | Theorems.hex_f4.hex_cb.Thm_CVQKD_Discrete_fiber_supported
-- name    : CVQKD.Discrete.fiber_supported
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:15.170167+00:00
-- url     : https://prove2.me/theorems/f4cb13c7-5814-50ca-a3b0-3fbb5ac43801
-- title:
--   fiber supported (Discrete.Radial.Duplicates)
-- statement:
--   In the `CVQKD.Discrete.Radial.Duplicates` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.fiber_supported`) establishes the formalized property **fiber supported** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.fiber_supported` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.fiber_supported {K : ℕ} (v : PhysicalSpace n) (hv : copyPhotonCutoff n K v = v) (d : Occupation (ABModes n)) : photons (ABModes n) (· ≤ K) (physicalEveEquiv n v d) = physicalEveEquiv n v d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Duplicates.lean#L28-L36

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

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

theorem CVQKD.Discrete.fiber_supported {K : ℕ} (v : PhysicalSpace n) (hv : copyPhotonCutoff n K v = v)
    (d : Occupation (ABModes n)) :
    photons (ABModes n) (· ≤ K) (physicalEveEquiv n v d) = physicalEveEquiv n v d := by sorry
