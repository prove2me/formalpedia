-- Prove2me | Theorems.hex_f7.hex_d5.Thm_CVQKD_Operator_integrable_rankOne_of_norm_sq
-- name    : CVQKD.Operator.integrable_rankOne_of_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:50.386496+00:00
-- url     : https://prove2.me/theorems/f7d59438-6dd2-57d4-8cb2-0fa441ec674a
-- title:
--   integrable rank One of norm sq (Operator.FiniteMixture)
-- statement:
--   In the `CVQKD.Operator.FiniteMixture` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.integrable_rankOne_of_norm_sq`) establishes the formalized property **integrable rank One of norm sq** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.integrable_rankOne_of_norm_sq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.integrable_rankOne_of_norm_sq {ψ : X → H} (hm : AEStronglyMeasurable ψ μ) (hi : Integrable (fun x => ‖ψ x‖ ^ 2) μ) : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/FiniteMixture.lean#L10-L15

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section
open scoped BigOperators
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
omit [FiniteDimensional ℂ H]

theorem CVQKD.Operator.integrable_rankOne_of_norm_sq {ψ : X → H}
    (hm : AEStronglyMeasurable ψ μ) (hi : Integrable (fun x => ‖ψ x‖ ^ 2) μ) :
    Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ := by sorry
