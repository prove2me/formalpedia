-- Prove2me | Theorems.hex_db.hex_88.Thm_CVQKD_Discrete_block_cost
-- name    : CVQKD.Discrete.block_cost
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:08.871058+00:00
-- url     : https://prove2.me/theorems/db884186-559d-50b5-a7bb-56458e35c864
-- title:
--   block cost (Discrete.Covariance.Block)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Block` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.block_cost`) establishes the formalized property **block cost** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 12 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.block_cost` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.block_cost {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n) : ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) * (∑' k, ∑' j, ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ) (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ) (finiteConditionalColumn n Λ y) k j)) = ENNReal.ofReal (R^(-x)) * ∏ i, oneMoment Λ x (recordCopy n y i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Block.lean#L21-L42

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem CVQKD.Discrete.block_cost {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n) :
    ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      (∑' k, ∑' j, ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ)
        (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ)
        (finiteConditionalColumn n Λ y) k j)) =
      ENNReal.ofReal (R^(-x)) * ∏ i, oneMoment Λ x (recordCopy n y i) := by sorry
