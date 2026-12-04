-- Prove2me | Theorems.hex_ed.hex_b0.Thm_GroundTheory_Automorphic_AutomorphicForm_eq_zero_of_petersson_inner_self_eq_zero
-- name    : GroundTheory.Automorphic.AutomorphicForm.eq_zero_of_petersson_inner_self_eq_zero
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:41.861204+00:00
-- url     : https://prove2.me/theorems/edb07bac-1048-5a3a-9d19-249a57c86dbe
-- title:
--   Automorphic Form: eq zero of petersson inner self eq zero
-- statement:
--   The Automorphic Form construction uses the eq zero of petersson inner self eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L138-L141

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.AutomorphicForm.eq_zero_of_petersson_inner_self_eq_zero {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (h : inner ℂ (cuspToL2 μ φ) (cuspToL2 μ φ) = 0) : φ = 0 := by sorry
