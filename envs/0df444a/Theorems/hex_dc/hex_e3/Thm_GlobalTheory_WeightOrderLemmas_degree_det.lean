-- Prove2me | Theorems.hex_dc.hex_e3.Thm_GlobalTheory_WeightOrderLemmas_degree_det
-- name    : GlobalTheory.WeightOrderLemmas.degree_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:20:59.163566+00:00
-- url     : https://prove2.me/theorems/dce3789f-efaa-55c6-9387-7b9e5c83f66b
-- title:
--   Weight Order Lemmas: degree det
-- statement:
--   The Weight Order Lemmas construction uses the degree det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1242-L1285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1242-L1285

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
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.degree_det (m : MonomialOrder.{0,0} (Lt Ix p q n))
    (hm : ∀ c d : Lt Ix p q n →₀ ℕ, Finsupp.weight wt c < Finsupp.weight wt d → c ≺[m] d) (t : Ix) :
    (xm p q n K t).det ≠ 0 ∧ m.degree (xm p q n K t).det =
      ∑ k : Fin n, if hk : (k : ℕ) < p then Finsupp.single ((t, Sum.inl ⟨k, hk⟩), k) 1 else 0 := by sorry
