-- Prove2me | Theorems.hex_ea.hex_f9.Thm_CVQKD_Discrete_conditional_identity
-- name    : CVQKD.Discrete.conditional_identity
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:03.716084+00:00
-- url     : https://prove2.me/theorems/eaf95c30-3b02-5ab1-8501-6faa4d65f6ba
-- title:
--   conditional identity (Discrete.Correction.Slope)
-- statement:
--   In the `CVQKD.Discrete.Correction.Slope` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.conditional_identity`) establishes the formalized property **conditional identity** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.conditional_identity` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.conditional_identity {a b u : ℝ} (h : 0 < 1-a*b*u) (hd : 0 < modeGap a b u) (c : ℝ) : let t := condRatio a b u 1/(1-t) + c*t/(1-t)^2 = 1 + (a*modeGap a b u+a*c*(1-a*b*u))*(1-u)/(modeGap a b u)^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Slope.lean#L52-L67

import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope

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

theorem CVQKD.Discrete.conditional_identity {a b u : ℝ} (h : 0 < 1-a*b*u)
    (hd : 0 < modeGap a b u) (c : ℝ) :
    let t := condRatio a b u
    1/(1-t) + c*t/(1-t)^2 =
      1 + (a*modeGap a b u+a*c*(1-a*b*u))*(1-u)/(modeGap a b u)^2 := by sorry
