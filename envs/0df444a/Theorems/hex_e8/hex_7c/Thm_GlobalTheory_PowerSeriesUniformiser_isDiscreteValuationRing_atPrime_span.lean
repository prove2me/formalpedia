-- Prove2me | Theorems.hex_e8.hex_7c.Thm_GlobalTheory_PowerSeriesUniformiser_isDiscreteValuationRing_atPrime_span
-- name    : GlobalTheory.PowerSeriesUniformiser.isDiscreteValuationRing_atPrime_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:18:01.821665+00:00
-- url     : https://prove2.me/theorems/e87c1250-9bb1-590b-9ba5-8ea70b86f2c7
-- title:
--   Power Series Uniformiser: is Discrete Valuation Ring at Prime span
-- statement:
--   The Power Series Uniformiser construction uses the is Discrete Valuation Ring at Prime span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDiscreteValuationRingLocalizationPowerSeriesUn.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDiscreteValuationRingLocalizationPowerSeriesUn.lean#L44-L56

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_d0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingLocalizationPowerSeriesUn
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_KeySmoothBase_isDiscreteValuationRing_atPrime_span
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyUnitModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PowerSeriesUniformiser

theorem GlobalTheory.PowerSeriesUniformiser.isDiscreteValuationRing_atPrime_span {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {π : R}
    (h0 : π ≠ 0) [(Ideal.span {π}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) := by sorry
