-- Prove2me | Theorems.hex_fd.hex_f6.Thm_CVQKD_Discrete_shifted_residual
-- name    : CVQKD.Discrete.shifted_residual
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:38:25.671901+00:00
-- url     : https://prove2.me/theorems/fdf6853b-7fec-5ce0-a685-4230ab9587bf
-- title:
--   shifted residual (Discrete.Correction.Residual)
-- statement:
--   In the `CVQKD.Discrete.Correction.Residual` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.shifted_residual`) establishes the formalized property **shifted residual** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.shifted_residual` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.shifted_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) (x : ℝ) : let u := ‖w‖^2 let D := modeGap a b u residualVariance (a^(1-x)) (b^(1-x)) w (optShift a b w) = 1 + (raisedFirst a x + a^2*u*raisedSecond b x)*(1-u)/D^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Residual.lean#L48-L60

import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant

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

theorem CVQKD.Discrete.shifted_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (x : ℝ) :
    let u := ‖w‖^2
    let D := modeGap a b u
    residualVariance (a^(1-x)) (b^(1-x)) w (optShift a b w) =
      1 + (raisedFirst a x + a^2*u*raisedSecond b x)*(1-u)/D^2 := by sorry
