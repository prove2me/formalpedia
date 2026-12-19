-- Prove2me | Theorems.hex_e6.hex_7c.Thm_UpperTheory_HilbertEisensteinWeightOne_center_finiteness_holds
-- name    : UpperTheory.HilbertEisensteinWeightOne.center_finiteness_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:55:47.657958+00:00
-- url     : https://prove2.me/theorems/e67ce1a6-2efe-5fdc-bacd-074cd76e0a8f
-- title:
--   Hilbert Eisenstein Weight One: center finiteness holds
-- statement:
--   The Hilbert Eisenstein Weight One construction uses the center finiteness holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CenterFinitenessHolds.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CenterFinitenessHolds.lean#L60-L87

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_b2.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CenterFinitenessHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.TR Matrix

theorem UpperTheory.HilbertEisensteinWeightOne.center_finiteness_holds : SPois → SInt → SSmooth → SZfin := by sorry
