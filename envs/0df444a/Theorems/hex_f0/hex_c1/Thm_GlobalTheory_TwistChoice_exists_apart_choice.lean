-- Prove2me | Theorems.hex_f0.hex_c1.Thm_GlobalTheory_TwistChoice_exists_apart_choice
-- name    : GlobalTheory.TwistChoice.exists_apart_choice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:44:32.979059+00:00
-- url     : https://prove2.me/theorems/f0c18cb9-0d07-5946-b06d-2d0e0dec4466
-- title:
--   Twist Choice: exists apart choice
-- statement:
--   The Twist Choice construction uses the exists apart choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L73-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L73-L96

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}

theorem GlobalTheory.TwistChoice.exists_apart_choice {ι : Type} {Z : ι → Type} (c : ∀ i, Z i → Finset (PlE D.host)) (P : ∀ i, Z i → Prop)
    (h : ∀ i (B : Finset (PlE D.host)), ∃ z, P i z ∧ Apart (c i z) B) (T : Finset ι) :
    ∃ f : ∀ i, Z i, (∀ i, P i (f i)) ∧ ∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → Apart (c i (f i)) (c i' (f i')) := by sorry
