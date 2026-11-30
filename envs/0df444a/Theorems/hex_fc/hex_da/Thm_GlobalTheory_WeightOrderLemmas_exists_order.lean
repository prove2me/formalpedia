-- Prove2me | Theorems.hex_fc.hex_da.Thm_GlobalTheory_WeightOrderLemmas_exists_order
-- name    : GlobalTheory.WeightOrderLemmas.exists_order
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:51.719798+00:00
-- url     : https://prove2.me/theorems/fcda4b01-71ab-5a1d-9ee8-2f780318e739
-- title:
--   Weight Order Lemmas: exists order
-- statement:
--   The Weight Order Lemmas construction uses the exists order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L18-L58

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type}

theorem GlobalTheory.WeightOrderLemmas.exists_order [Finite σ] (w : σ → ℕ) :
    ∃ m : MonomialOrder.{0,0} σ, ∀ c d : σ →₀ ℕ, Finsupp.weight w c < Finsupp.weight w d → c ≺[m] d := by sorry
