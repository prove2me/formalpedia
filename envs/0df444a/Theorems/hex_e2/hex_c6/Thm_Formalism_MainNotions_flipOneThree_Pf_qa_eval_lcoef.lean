-- Prove2me | Theorems.hex_e2.hex_c6.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_eval_lcoef
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_eval_lcoef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:01:46.027822+00:00
-- url     : https://prove2.me/theorems/e2c6ca03-d39f-56bc-a42f-667eb813005e
-- title:
--   Pf: qa eval lcoef
-- statement:
--   The Pf construction uses the qa eval lcoef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L39-L48

import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Definitions.hex_d5.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionBlockEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K σ ρ : Type} [Field K]

theorem Formalism.MainNotions.flipOneThree.Pf.qa_eval_lcoef (L : MvPolynomial ρ K →ₗ[K] K) (x : σ → K) (h : MvPolynomial σ (MvPolynomial ρ K)) :
    eval x (lcoef L h) = L (eval (fun i => C (x i)) h) := by sorry
