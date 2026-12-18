-- Prove2me | Theorems.hex_f5.hex_96.Thm_GlobalTheory_RowBasic_c4
-- name    : GlobalTheory.RowBasic.c4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:54:11.527457+00:00
-- url     : https://prove2.me/theorems/f596b994-c248-512f-9a9a-4db564e8fe05
-- title:
--   Row Basic: c4
-- statement:
--   The Row Basic construction uses the c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowUnfoldingBasicHypotheses.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowUnfoldingBasicHypotheses.lean#L26-L36

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvarianStatement
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariantStatement
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingJointDataJointlySmoothThetaEvenIndexStatement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestFlippedFiniteTensorRowIsThetaFunctionStatement
import Definitions.hex_b0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestHeisenbergCombinationsJointRowGoodStatement
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestExistsCombinationsOfExpansionStatement
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_b5.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowUnfoldingBasicHypotheses
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowBasic

theorem GlobalTheory.RowBasic.c4 : Big fun ch => ∀ t Φ β M, IsTermVol t ch.S.toGridChoice Φ β M → IsHaarDef M := by sorry
