-- Prove2me | Theorems.hex_f9.hex_2b.Thm_GlobalTheory_TwV_Lt_dGT_zero
-- name    : GlobalTheory.TwV.Lt.dGT_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:21.76356+00:00
-- url     : https://prove2.me/theorems/f92bb3bd-217a-5c76-809e-2741514fd73c
-- title:
--   Lt: d GT zero
-- statement:
--   The Lt construction uses the d GT zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ThetaSeriesDataHypothesesBelowMaximalLevel.lean#L139-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ThetaSeriesDataHypothesesBelowMaximalLevel.lean#L139-L139

import Mathlib
import Definitions.hex_5c.hex_d5.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAdmAt
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Theorems.hex_f3.hex_3b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Count_dGT_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Lt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert
open Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ
open Formalism.L2.KerInert.AdmLoc (pendG CurveIn XiIn)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.Lt.dGT_zero (D : D7) (u : D.what₂.Word) (p : ℕ) : dGT D u p 0 = 0 := by sorry
