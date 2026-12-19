-- Prove2me | Theorems.hex_ff.hex_aa.Thm_CVQKD_Energy_integral_symmetricCross_norm_le
-- name    : CVQKD.Energy.integral_symmetricCross_norm_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.555983+00:00
-- url     : https://prove2.me/theorems/ffaa044b-66e9-5474-9ce8-108c8657693a
-- title:
--   integral symmetric Cross norm le (Energy.CrossTerm)
-- statement:
--   In the `CVQKD.Energy.CrossTerm` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.integral_symmetricCross_norm_le`) establishes the following result: Integrated Hermitian cross-term estimate for any positive measured field. Its integrability premises are discharged by the actual optical map.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integral_symmetricCross_norm_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.integral_symmetricCross_norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (Φ : X → HermitianTC H →ₗ[ℝ] HermitianTC G) (hΦ : ∀ x T, Positive T → Positive (Φ x T)) {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H) (hiA : Integrable (fun x => realTrace (Φ x (sandwichMap A T))) μ) (hiB : Integrable (fun x => realTrace (Φ x (sandwichMap B T))) μ) (hiH : Integrable (fun x => ‖Φ x (symmet...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/CrossTerm.lean#L133-L156

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Energy.integral_symmetricCross_norm_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Φ : X → HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ x T, Positive T → Positive (Φ x T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H)
    (hiA : Integrable (fun x => realTrace (Φ x (sandwichMap A T))) μ)
    (hiB : Integrable (fun x => realTrace (Φ x (sandwichMap B T))) μ)
    (hiH : Integrable (fun x => ‖Φ x (symmetricCross T A B)‖) μ) :
    (∫ x, ‖Φ x (symmetricCross T A B)‖ ∂μ) ≤
      2 * Real.sqrt ((∫ x, realTrace (Φ x (sandwichMap A T)) ∂μ) *
        (∫ x, realTrace (Φ x (sandwichMap B T)) ∂μ)) := by sorry
