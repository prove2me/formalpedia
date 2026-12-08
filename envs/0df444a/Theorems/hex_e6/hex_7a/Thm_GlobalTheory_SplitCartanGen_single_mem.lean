-- Prove2me | Theorems.hex_e6.hex_7a.Thm_GlobalTheory_SplitCartanGen_single_mem
-- name    : GlobalTheory.SplitCartanGen.single_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:11:32.968689+00:00
-- url     : https://prove2.me/theorems/e67ac2b3-4f88-51d9-a73e-ec1757e3eacc
-- title:
--   Split Cartan Gen: single mem
-- statement:
--   The Split Cartan Gen construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceUnitaryPointMemHeckeClosure.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceUnitaryPointMemHeckeClosure.lean#L45-L64

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisOSumSmul
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFrameLatticeIffIntegralCoords
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceUnitaryPointMemHeckeClosure
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_single_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_PlaceDiv_single_mem
import Theorems.hex_f3.hex_79.Thm_GlobalTheory_SplitCoord_single_mem
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_TriangleRows_single_mem
import Theorems.hex_53.hex_69.Thm_GlobalTheory_UnRep_StdInhab_single_mem
import Theorems.hex_81.hex_c2.Thm_GlobalTheory_UnitarySwap_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitCartanGen
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem GlobalTheory.SplitCartanGen.single_mem {ϖ : v.adicCompletion F} (h0 : ϖ ≠ 0) (hϖO : ϖ ∈ Ov F v) (i : Fin n) :
    dg (Pi.mulSingle i (Units.mk0 ϖ h0)) ∈ heckeL (n := n) ϖ := by sorry
