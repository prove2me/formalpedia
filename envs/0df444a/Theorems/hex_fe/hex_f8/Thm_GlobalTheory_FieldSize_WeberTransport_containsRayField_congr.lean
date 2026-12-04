-- Prove2me | Theorems.hex_fe.hex_f8.Thm_GlobalTheory_FieldSize_WeberTransport_containsRayField_congr
-- name    : GlobalTheory.FieldSize.WeberTransport.containsRayField_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:37.498858+00:00
-- url     : https://prove2.me/theorems/fef82de3-9250-5857-ab3b-fa8aeb406d9e
-- title:
--   Weber Transport: contains Ray Field congr
-- statement:
--   The Weber Transport construction uses the contains Ray Field congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesMemOfContainsRayField.lean#L23-L47

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersSqrtNegThreeModFour
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_26.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetOfContainsRayFiStatement
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesMemOfContainsRayField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.WeberTransport

theorem GlobalTheory.FieldSize.WeberTransport.containsRayField_congr {K L K' L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field K'] [NumberField K'] [Field L'] [NumberField L'] (φ : K →+* L) (φ' : K' →+* L') (eK : K ≃+* K') (eL : L ≃+* L')
    (hc : ∀ x, φ' (eK x) = eL (φ x)) (n : ℕ) (h : GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField φ n) :
    GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField φ' n := by sorry
