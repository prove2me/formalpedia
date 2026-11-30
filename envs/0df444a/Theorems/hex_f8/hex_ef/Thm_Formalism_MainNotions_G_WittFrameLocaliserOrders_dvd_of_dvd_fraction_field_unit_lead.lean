-- Prove2me | Theorems.hex_f8.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_dvd_of_dvd_fraction_field_unit_lead
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.dvd_of_dvd_fraction_field_unit_lead
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:55:30.519945+00:00
-- url     : https://prove2.me/theorems/f8ef7047-4a93-5551-88a0-00dc1ac0f0ad
-- title:
--   Witt Frame Localiser Orders: dvd of dvd fraction field unit lead
-- statement:
--   The Witt Frame Localiser Orders construction uses the dvd of dvd fraction field unit lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4999-L5038
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4999-L5038

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.dvd_of_dvd_fraction_field_unit_lead {R0 : Type} [CommRing R0] [IsDomain R0] {σ : Type} (m : MonomialOrder σ)
    (b G : MvPolynomial σ R0) (hb : IsUnit (m.leadingCoeff b))
    (h : MvPolynomial.map (algebraMap R0 (FractionRing R0)) b ∣
      MvPolynomial.map (algebraMap R0 (FractionRing R0)) G) : b ∣ G := by sorry
