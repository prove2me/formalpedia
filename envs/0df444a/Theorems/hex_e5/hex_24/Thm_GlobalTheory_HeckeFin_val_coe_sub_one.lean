-- Prove2me | Theorems.hex_e5.hex_24.Thm_GlobalTheory_HeckeFin_val_coe_sub_one
-- name    : GlobalTheory.HeckeFin.val_coe_sub_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:59:19.471125+00:00
-- url     : https://prove2.me/theorems/e524b014-86ab-527c-8fe9-fe06f4e97f05
-- title:
--   Hecke Fin: val coe sub one
-- statement:
--   The Hecke Fin construction uses the val coe sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial.lean#L39-L42

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_65.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticRingOfIntegersMulMemSpanOneGenStatement
import Definitions.hex_f4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlaceStatement
import Definitions.hex_4b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongrModPowResidueDegreeOneFactorsStatement
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowValuationDivSubOneLeOfCongrStatement
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
open GlobalTheory GlobalTheory.HeckeFin

theorem GlobalTheory.HeckeFin.val_coe_sub_one (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (a : E) :
    Valued.v (algebraMap E (v.adicCompletion E) a - 1) = v.valuation E (a - 1) := by sorry
