-- Prove2me | Theorems.hex_e1.hex_55.Thm_Ad3_GA_unipotentTranslateContinuity_setIntegral_eq_of_shift
-- name    : Ad3.GA.unipotentTranslateContinuity.setIntegral_eq_of_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:19.501974+00:00
-- url     : https://prove2.me/theorems/e1556aac-aa88-5b38-9a59-53ce2cd25f16
-- title:
--   unipotent Translate Continuity: set Integral eq of shift
-- statement:
--   The unipotent Translate Continuity construction uses the set Integral eq of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L88-L101

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem Ad3.GA.unipotentTranslateContinuity.setIntegral_eq_of_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → 𝔸[ℚ]) → ℂ}
    (hF : ∀ y i s, F (y + Pi.single i s) = F y) :
    ∫ y in vecDomain ℚ ι, F y ∂vecMeasure ℚ ι = F 0 := by sorry
