-- Prove2me | Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_leading_part_normal_degree
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.leading_part_normal_degree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:41:22.77656+00:00
-- url     : https://prove2.me/theorems/fe05677d-3738-4d87-960a-c4dcdd413dac
-- title:
--   Witt Frame Localiser Orders: leading part normal degree
-- statement:
--   The Witt Frame Localiser Orders construction uses the leading part normal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3105-L3113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3105-L3113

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
variable {n' k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.leading_part_normal_degree {O : Type} [CommRing O] [IsDomain O] (r o : ℕ) (a : KK O) (P : MvPolynomial (TV n' k) O)
    (hP : IsWeightedHomogeneous (normalVariableWeight n' k r) P o) :
    ∀ m ∈ (C a * MvPolynomial.map (algebraMap O (KK O)) P).support, normDeg r m = o := by sorry
