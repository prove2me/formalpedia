-- Prove2me | Theorems.hex_ec.hex_6a.Thm_P2M_GlobalTheory_BetaArchPf_host_d_mod__1796577210a5
-- name    : P2M_GlobalTheory_BetaArchPf_host_d_mod__1796577210a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:56.155305+00:00
-- url     : https://prove2.me/theorems/ec6a9803-05d5-5828-90e4-3a3e95ee2f52
-- title:
--   P2 M Global Theory Beta Arch Pf host d mod  1796577210a5: P2 M Global Theory Beta Arch Pf host d mod  1796577210a5
-- statement:
--   The P2 M Global Theory Beta Arch Pf host d mod  1796577210a5 construction uses the P2 M Global Theory Beta Arch Pf host d mod  1796577210a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaConjugateMeanLogAbsBoundOfTransport.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaConjugateMeanLogAbsBoundOfTransport.lean#L21-L22

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_29.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogNormConjugatesOverIdealClassesStatement
import Definitions.hex_f5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeightStatement
import Definitions.hex_1f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormPowSixMulDiscriminantClassInvStatement
import Definitions.hex_87.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassMeanLogNormDiscChowlaSelbergStatement
import Definitions.hex_59.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImagQuadraticSubfieldOfToricCMFieldDataStatement
import Definitions.hex_22.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBoundStatement
import Definitions.hex_7d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaConjugateMeanLogAbsBoundOfTransport
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport GlobalTheory.SqTop GlobalTheory.FunObj.SqNum
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.BetaArchPf

theorem P2M_GlobalTheory_BetaArchPf_host_d_mod__1796577210a5 (D : Formalism.BasicNotions.D7) : D.host.d % 4 = 3 := by sorry

alias «GlobalTheory».«BetaArchPf».«host_d_mod'» := P2M_GlobalTheory_BetaArchPf_host_d_mod__1796577210a5
