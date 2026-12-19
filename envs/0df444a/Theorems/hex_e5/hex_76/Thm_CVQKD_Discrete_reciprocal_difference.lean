-- Prove2me | Theorems.hex_e5.hex_76.Thm_CVQKD_Discrete_reciprocal_difference
-- name    : CVQKD.Discrete.reciprocal_difference
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:13.000477+00:00
-- url     : https://prove2.me/theorems/e5767a86-64d8-5c86-ac0e-092a5d2d4ad1
-- title:
--   reciprocal difference (Discrete.Correction.Derivative)
-- statement:
--   In the `CVQKD.Discrete.Correction.Derivative` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.reciprocal_difference`) establishes the formalized property **reciprocal difference** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.reciprocal_difference` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.reciprocal_difference {a b t u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) : thermalReciprocal a t - thermalReciprocal b t ≤ thermalReciprocal a u - thermalReciprocal b u`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Derivative.lean#L38-L64

import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare
import Definitions.hex_bc.hex_86.Def_CVQKD_Discrete_Correction_Derivative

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

theorem CVQKD.Discrete.reciprocal_difference {a b t u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) :
    thermalReciprocal a t - thermalReciprocal b t ≤
      thermalReciprocal a u - thermalReciprocal b u := by sorry
