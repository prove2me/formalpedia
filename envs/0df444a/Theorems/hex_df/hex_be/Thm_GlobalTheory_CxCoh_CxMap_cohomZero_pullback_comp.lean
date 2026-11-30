-- Prove2me | Theorems.hex_df.hex_be.Thm_GlobalTheory_CxCoh_CxMap_cohomZero_pullback_comp
-- name    : GlobalTheory.CxCoh.CxMap.cohomZero_pullback_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:48.380317+00:00
-- url     : https://prove2.me/theorems/dfbe60de-a672-5394-baa6-02da7ce69530
-- title:
--   Cx Map: cohom Zero pullback comp
-- statement:
--   The Cx Map construction uses the cohom Zero pullback comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullbackBijectiveDegreesOneTwo.lean#L267-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullbackBijectiveDegreesOneTwo.lean#L267-L267

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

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
open CategoryTheory
open GlobalTheory GlobalTheory.CxCoh
universe u u' u''
attribute [instance] Coef.grp
variable {C : Type u} [Category.{0} C] {C' : Type u'} [Category.{0} C'] {C'' : Type u''} [Category.{0} C'']
open GlobalTheory.CxCoh.CxMap
variable {K : Cx C} {K' : Cx C'} {K'' : Cx C''} (m : CxMap K K')

theorem GlobalTheory.CxCoh.CxMap.cohomZero_pullback_comp (n : CxMap K' K'') (c : K.H0) : (m.comp n).h0 c = n.h0 (m.h0 c) := by sorry
