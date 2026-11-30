-- Prove2me | Theorems.hex_ef.hex_eb.Thm_GlobalTheory_ThetaUnfold_vecMul_ratGL_mul
-- name    : GlobalTheory.ThetaUnfold.vecMul_ratGL_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:34:10.540054+00:00
-- url     : https://prove2.me/theorems/efeb407a-f65a-50a3-ac6d-7416e179ab00
-- title:
--   Theta Unfold: vec Mul rat GL mul
-- statement:
--   The Theta Unfold construction uses the vec Mul rat GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L141-L146

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
open GlobalTheory.CuspRep
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]

theorem GlobalTheory.ThetaUnfold.vecMul_ratGL_mul (ξ : Fin a → E) (γ : GL (Fin a) E) (g : GA E a) :
    (algebraMap E (Ad E) ∘ ξ) ᵥ* (ratGL E a γ * g).val = (algebraMap E (Ad E) ∘ (ξ ᵥ* γ.val)) ᵥ* g.val := by sorry
