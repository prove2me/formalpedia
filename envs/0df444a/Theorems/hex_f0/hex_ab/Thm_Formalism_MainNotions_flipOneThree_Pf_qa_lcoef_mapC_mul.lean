-- Prove2me | Theorems.hex_f0.hex_ab.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_lcoef_mapC_mul
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_lcoef_mapC_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:54.942324+00:00
-- url     : https://prove2.me/theorems/f0ab4a99-028a-4927-8b0b-07d0da0b6ea3
-- title:
--   Pf: qa lcoef map C mul
-- statement:
--   The Pf construction uses the qa lcoef map C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L31-L37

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

theorem Formalism.MainNotions.flipOneThree.Pf.qa_lcoef_mapC_mul (L : MvPolynomial ρ K →ₗ[K] K) (G : MvPolynomial σ K)
    (h : MvPolynomial σ (MvPolynomial ρ K)) : lcoef L (map C G * h) = G * lcoef L h := by sorry
