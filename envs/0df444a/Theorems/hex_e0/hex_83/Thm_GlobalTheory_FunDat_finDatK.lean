-- Prove2me | Theorems.hex_e0.hex_83.Thm_GlobalTheory_FunDat_finDatK
-- name    : GlobalTheory.FunDat.finDatK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:52:02.897736+00:00
-- url     : https://prove2.me/theorems/e0836cef-5ebe-5d39-a623-b56df91523ff
-- title:
--   Fun Dat: fin Dat K
-- statement:
--   The Fun Dat construction uses the fin Dat K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDataBound.lean#L236-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDataBound.lean#L236-L236

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlipsLossBoundedAtExceptionalPlaces
import Definitions.hex_e4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedTensorUnfoldingIntegralValuationLossBoundStatement
import Definitions.hex_45.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDataBound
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RowTest GlobalTheory.SumSize GlobalTheory.RowClaim
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FunDat

theorem GlobalTheory.FunDat.finDatK : GlobalTheory.FunPr.Hypotheses₂ → FinDatK := by sorry
