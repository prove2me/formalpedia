-- Prove2me | Theorems.hex_e2.hex_86.Thm_QEC_Coding_BDL26RXDecoderAdapter_rxStepOutput_component_sum
-- name    : QEC.Coding.BDL26RXDecoderAdapter.rxStepOutput_component_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:23:20.840201+00:00
-- url     : https://prove2.me/theorems/e2869b7b-08c8-4b60-9434-3edfba0fb6ef
-- title:
--   BDL26 RXDecoder Adapter: rx Step Output component sum
-- statement:
--   The BDL26 RXDecoder Adapter construction uses the rx Step Output component sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L848-L852
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L848-L852

import Definitions.hex_4b.hex_e9.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Decomposition
import Definitions.hex_81.hex_78.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Coordinates
import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
import Definitions.hex_86.hex_21.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Lifts
import Definitions.hex_b8.hex_44.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Representative
import Definitions.hex_e5.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Graph
import Definitions.hex_19.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Sectors
import Definitions.hex_3f.hex_b2.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Induced
import Definitions.hex_ad.hex_3c.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Budgets
import Definitions.hex_b7.hex_5a.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_LocalComplexes
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_24.hex_72.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter
import Theorems.hex_82.hex_44.Thm_QEC_Semantics_QuditSubsystem_ScalarCompression_sum

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph BDL26AlternatingCochain MultiscaleDecoder RXCoarseGraining
open BDL26RZMap1CoordinateBridge (tannerCoboundary0 tannerCoboundary1)
open scoped Classical BigOperators
open BDL26IndexedDecoder BDL26AlternatingCochain
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
open RXCoarseGrainingData

theorem QEC.Coding.BDL26RXDecoderAdapter.rxStepOutput_component_sum (h : i.val % 2 = 0)
    (sigma : (indexedFamily S depth).Syndrome i.succ) :
    (rxStepOutput S depth i h sigma).correction =
      (rxStepOutput S depth i h sigma).localComponents.sum := by sorry
