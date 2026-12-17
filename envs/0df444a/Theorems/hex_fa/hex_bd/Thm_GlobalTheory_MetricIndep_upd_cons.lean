-- Prove2me | Theorems.hex_fa.hex_bd.Thm_GlobalTheory_MetricIndep_upd_cons
-- name    : GlobalTheory.MetricIndep.upd_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:44.772813+00:00
-- url     : https://prove2.me/theorems/fabdac6f-a14f-5dc5-b283-c31df68ecd3b
-- title:
--   Metric Indep: upd cons
-- statement:
--   The Metric Indep construction uses the upd cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReciprocityDefectIndependentFirstMetric.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReciprocityDefectIndependentFirstMetric.lean#L46-L48

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLelongFormulaSectionProjectiveStatement
import Definitions.hex_4e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernIntegralAdditiveInFactorStatement
import Definitions.hex_11.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothWeightedLineBundleLogSectionNormProperties
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSectionIntegrableMixedChernProjectiveStatement
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormFiniteIntegrablePointClosureStatement
import Definitions.hex_49.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureEqOfIsometricProj
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothWeightedLineBundleIsometryCalculus
import Definitions.hex_06.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureComplOpenGenericP
import Definitions.hex_c9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernMeasureFiniteIntegrableProjectiveStatement
import Definitions.hex_aa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightEqOneIffClosureDimProjective
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReciprocityDefectIndependentFirstMetric
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MetricIndep

theorem GlobalTheory.MetricIndep.upd_cons {α : Type*} {n : ℕ} (a b : α) (L : Fin n → α) :
    Function.update (Fin.cons a L : Fin (n + 1) → α) 0 b = Fin.cons b L := by sorry
