-- Prove2me | Theorems.hex_e0.hex_47.Thm_CVQKD_SecondSimplification_cutoffProjectedReduction
-- name    : CVQKD.SecondSimplification.cutoffProjectedReduction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:12.300483+00:00
-- url     : https://prove2.me/theorems/e047ed43-fe77-5012-a700-4450d067da6b
-- title:
--   cutoff Projected Reduction (SecondSimplification.ProjectedReduction)
-- statement:
--   In the `CVQKD.SecondSimplification.ProjectedReduction` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.cutoffProjectedReduction`) establishes the following result: Projection, exact finite recovery, controlled inversion of both records, and positive flag discard produce the actual full-record resource.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 6, importing 15 definition bundles and 13 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.cutoffProjectedReduction` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.cutoffProjectedReduction (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A) (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedReduction.lean#L37-L97

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The complete recovered full-record resource with a subnormalised
auxiliary reference. Gaussian integrability and finite leakage follow from the
proved component mass cap; redundant normalization fields are not assumed. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude CVQKD.Energy CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

theorem CVQKD.SecondSimplification.cutoffProjectedReduction
    (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (A : Set (Records n)) (hA : MeasurableSet A) (hAi : AcceptanceInvariant n A)
    (ε b : ℝ) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    SubnormalResourceConclusion n K η b (2 * Real.sqrt (deFinettiCoefficient n K η * ε))
      A cert.width (ofPositive ρ hρ) := by sorry
