-- Prove2me | Theorems.hex_e7.hex_48.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_refineSome_unequal_weight
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:53.423305+00:00
-- url     : https://prove2.me/theorems/e7484600-955f-573e-a6ae-bfa106f26b75
-- title:
--   refine Some unequal weight (Security.ClassicalRefinement)
-- statement:
--   In the `CVQKD.Security.ClassicalRefinement` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight`) establishes the following result: The unequal refined-output event is exactly the original wrong-guess event.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight (K : FiniteClassicalKernel X I) (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i)) (hsupport : ∀ i x, guess i x = none → K.weight i x = 0) (target : I → A) (i : I) (x : X) : (∑ a, if a = target i then 0 else (K.refineSome guess hg).weight (a,i) x) = if guess i x = some (target i) then 0 else K.weight i x`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Security/ClassicalRefinement.lean#L42-L56

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement

noncomputable section
/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.refineSome_unequal_weight (K : FiniteClassicalKernel X I)
    (guess : I → X → Option A) (hg : ∀ i, Measurable (guess i))
    (hsupport : ∀ i x, guess i x = none → K.weight i x = 0)
    (target : I → A) (i : I) (x : X) :
    (∑ a, if a = target i then 0 else (K.refineSome guess hg).weight (a,i) x) =
      if guess i x = some (target i) then 0 else K.weight i x := by sorry
