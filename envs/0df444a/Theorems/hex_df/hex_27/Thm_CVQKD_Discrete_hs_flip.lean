-- Prove2me | Theorems.hex_df.hex_27.Thm_CVQKD_Discrete_hs_flip
-- name    : CVQKD.Discrete.hs_flip
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:07.960557+00:00
-- url     : https://prove2.me/theorems/df274575-f92b-52cd-bbb7-672db39a24ae
-- title:
--   hs flip (Discrete.Moment.Completion)
-- statement:
--   In the `CVQKD.Discrete.Moment.Completion` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.hs_flip`) establishes the following result: Hilbert–Schmidt comparison expressed entirely on the output space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.hs_flip` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.hs_flip (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ G) (D : G →L[ℂ] H) : (∑' j, ENNReal.ofReal (‖D (d j)‖^2)) = ∑' i, ENNReal.ofReal (‖adjoint D (b i)‖^2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Completion.lean#L36-L43

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered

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

theorem CVQKD.Discrete.hs_flip (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ G) (D : G →L[ℂ] H) :
    (∑' j, ENNReal.ofReal (‖D (d j)‖^2)) =
      ∑' i, ENNReal.ofReal (‖adjoint D (b i)‖^2) := by sorry
