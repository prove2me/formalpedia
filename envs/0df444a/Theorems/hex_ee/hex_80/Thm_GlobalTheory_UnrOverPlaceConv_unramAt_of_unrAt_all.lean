-- Prove2me | Theorems.hex_ee.hex_80.Thm_GlobalTheory_UnrOverPlaceConv_unramAt_of_unrAt_all
-- name    : GlobalTheory.UnrOverPlaceConv.unramAt_of_unrAt_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:36:37.978567+00:00
-- url     : https://prove2.me/theorems/ee8006ef-c439-5879-be5d-f9cea8e0c09a
-- title:
--   Unr Over Place Conv: unram At of unr At all
-- statement:
--   The Unr Over Place Conv construction uses the unram At of unr At all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnramifiedAtPlaceIdempotentOfUnramifiedOverPla.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnramifiedAtPlaceIdempotentOfUnramifiedOverPla.lean#L27-L44

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleHypothesesOfStandingStatement
import Definitions.hex_b0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeCharMul
import Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridCharactersArchExponentsGapGtRank
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankSumLt
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_0a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAbovePlaceOfTrivialUnits
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_81.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharTrivialOnIntegralUnitsAtPlace
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfUnramifiedOverPla
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.UnrOverPlaceConv
open GlobalTheory.IdemSupport

theorem GlobalTheory.UnrOverPlaceConv.unramAt_of_unrAt_all : ∀ {D : D7} {χ : (AE D)ˣ →* Circle} {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F},
    IsPlaceIdem D v ε → (∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v → GlobalTheory.LFun.UnrAt χ w) →
    GlobalTheory.WeilParts.UnramAt ε χ := by sorry
