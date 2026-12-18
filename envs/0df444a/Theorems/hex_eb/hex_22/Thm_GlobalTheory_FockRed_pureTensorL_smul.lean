-- Prove2me | Theorems.hex_eb.hex_22.Thm_GlobalTheory_FockRed_pureTensorL_smul
-- name    : GlobalTheory.FockRed.pureTensorL_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:06:19.992979+00:00
-- url     : https://prove2.me/theorems/eb22121d-ec83-5d2c-b67f-e5175a54006a
-- title:
--   Fock Red: pure Tensor L smul
-- statement:
--   The Fock Red construction uses the pure Tensor L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodReductionToFockVectorsLargeDepth.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodReductionToFockVectorsLargeDepth.lean#L27-L30

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_73.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowUnfoldingBasicHypothesesStatement
import Definitions.hex_f3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedVectorsAreCombinationsOfVacuaOfLargeDepthStatement
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepthStatement
import Definitions.hex_43.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestCellValueOfStepsLargeDepth
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefinitePeriodDependsOnProductFunction
import Definitions.hex_a6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodReductionToFockVectorsLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.FockRed
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FockRed.pureTensorL_smul {ι X : Type} (A : ι → (X → ℂ) → X → ℂ) (hA : ∀ i (c : ℂ) g, A i (c • g) = c • A i g)
    (c : ℂ) (f : X → ℂ) : pureTensorL A (c • f) = c • pureTensorL A f := by sorry
