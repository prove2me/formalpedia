-- Prove2me | Theorems.hex_f4.hex_de.Thm_CVQKD_SecondSimplification_announcementEve_positive_subnormal
-- name    : CVQKD.SecondSimplification.announcementEve_positive_subnormal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:10.08942+00:00
-- url     : https://prove2.me/theorems/f4de8309-2a47-50f2-a11d-4f2bc8bf7906
-- title:
--   announcement Eve positive subnormal (SecondSimplification.SubnormalReference)
-- statement:
--   In the `CVQKD.SecondSimplification.SubnormalReference` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.announcementEve_positive_subnormal`) establishes the formalized property **announcement Eve positive subnormal** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: The literal Gaussian and finite-announcement reference laws for positive fields with trace at most one. No component or flag is normalised.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.announcementEve_positive_subnormal` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.announcementEve_positive_subnormal (n : ℕ) {announce : Outcome n → C} (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) : Positive (announcementEveReference n announce s σ μ c)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SubnormalReference.lean#L76-L85

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The literal Gaussian and finite-announcement reference laws for positive
fields with trace at most one. No component or flag is normalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
omit [Fintype C]

theorem CVQKD.SecondSimplification.announcementEve_positive_subnormal (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (c : C) :
    Positive (announcementEveReference n announce s σ μ c) := by sorry
