-- Prove2me | Theorems.hex_fb.hex_52.Thm_CVQKD_Discrete_coldDrop_mono
-- name    : CVQKD.Discrete.coldDrop_mono
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:37.354322+00:00
-- url     : https://prove2.me/theorems/fb521a82-31a4-5a0b-a704-4343ec49aae6
-- title:
--   cold Drop mono (Discrete.Correction.Interval)
-- statement:
--   In the `CVQKD.Discrete.Correction.Interval` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.coldDrop_mono`) establishes the formalized property **cold Drop mono** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.coldDrop_mono` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.coldDrop_mono {x t u : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) : coldDrop t x ≤ coldDrop u x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Interval.lean#L50-L60

import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_bc.hex_86.Def_CVQKD_Discrete_Correction_Derivative
import Definitions.hex_b9.hex_16.Def_CVQKD_Discrete_Correction_Interval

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

theorem CVQKD.Discrete.coldDrop_mono {x t u : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u < 1) : coldDrop t x ≤ coldDrop u x := by sorry
