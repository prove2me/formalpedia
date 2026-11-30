-- Prove2me | Theorems.hex_ff.hex_1e.Thm_Formalism_MainNotions_LeviCoordinates_adelic_unimodular_of_finite_covolume
-- name    : Formalism.MainNotions.LeviCoordinates.adelic_unimodular_of_finite_covolume
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:53.368351+00:00
-- url     : https://prove2.me/theorems/ff1ec0b0-7b3f-5d09-a058-89857e0679a6
-- title:
--   Levi Coordinates: adelic unimodular of finite covolume
-- statement:
--   The Levi Coordinates construction uses the adelic unimodular of finite covolume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L12-L18

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_83.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrRightOfFinite
import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.adelic_unimodular_of_finite_covolume (X : CData) (hd : RegData X) (hV : X.FinVol) : UnimodA X := by sorry
