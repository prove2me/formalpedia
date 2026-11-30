-- Prove2me | Theorems.hex_f6.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_mul_mem_PolAB
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_mul_mem_PolAB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:15.233103+00:00
-- url     : https://prove2.me/theorems/f68fd53e-90e1-5984-a0f9-e70548e63ed3
-- title:
--   Pf: ta mul mem Pol AB
-- statement:
--   The Pf construction uses the ta mul mem Pol AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L119-L124

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.ta_mul_mem_PolAB {K : Type} [Field K] {k P Q : ℕ} (f1 f2 : MvPolynomial (Fin k) K)
    (h1 : f1.IsHomogeneous P) (h2 : f2.IsHomogeneous Q) :
    rename Sum.inl f1 * rename Sum.inr f2 ∈ PolAB K k P Q := by sorry
