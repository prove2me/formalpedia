-- Prove2me | Theorems.hex_ef.hex_e5.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_lamOf_apply
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_lamOf_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:21:01.758387+00:00
-- url     : https://prove2.me/theorems/efe54308-4277-5bf4-b9b2-43c0bbab84b5
-- title:
--   Pf: qa lam Of apply
-- statement:
--   The Pf construction uses the qa lam Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L108-L109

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
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.qa_lamOf_apply (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K)
    (x : MvPolynomial (Bool × (Fin (r + 1 + 1) × Fin (r + 1 + 1))) K) : lamOf K r L x = lcoef L (sub2 K r x) := by sorry
