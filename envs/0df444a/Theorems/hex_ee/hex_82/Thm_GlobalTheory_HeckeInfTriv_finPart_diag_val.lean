-- Prove2me | Theorems.hex_ee.hex_82.Thm_GlobalTheory_HeckeInfTriv_finPart_diag_val
-- name    : GlobalTheory.HeckeInfTriv.finPart_diag_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:20.798945+00:00
-- url     : https://prove2.me/theorems/ee82c822-cb4b-5bb5-86ca-7571bc9ecbb1
-- title:
--   Hecke Inf Triv: fin Part diag val
-- statement:
--   The Hecke Inf Triv construction uses the fin Part diag val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOne.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOne.lean#L74-L76

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharConstOnTranslatesTrivialStatement
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsResidueClassNearRealEmbeddingsStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueDegreeOneOfLinearMemStatement
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticExistsIntegralGeneratorCommonDenominatoStatement
import Definitions.hex_4f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinitePlaceEqOfEmbeddingCompAlgebraMapEqStatement
import Definitions.hex_40.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImEmbeddingNeZeroOfNotMemRangeOfTotallyRealQuadrStatement
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOne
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
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit NumberField.mixedEmbedding
open GlobalTheory GlobalTheory.HeckeInfTriv
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeInfTriv.finPart_diag_val (v : HeightOneSpectrum (𝓞 E)) (k : Eˣ) :
    ((finPart E v (diagUnits E k) : (v.adicCompletion E)ˣ) : v.adicCompletion E) =
      algebraMap E (v.adicCompletion E) (k : E) := by sorry
