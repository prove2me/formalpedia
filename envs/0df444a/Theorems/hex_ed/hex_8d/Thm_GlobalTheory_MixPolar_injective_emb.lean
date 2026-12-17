-- Prove2me | Theorems.hex_ed.hex_8d.Thm_GlobalTheory_MixPolar_injective_emb
-- name    : GlobalTheory.MixPolar.injective_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:29:03.378771+00:00
-- url     : https://prove2.me/theorems/ed8d3f0f-bc78-5303-91da-c126f24e90c5
-- title:
--   Mix Polar: injective emb
-- statement:
--   The Mix Polar construction uses the injective emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedArchLogNormIntegralEqSumEmbeddings.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedArchLogNormIntegralEqSumEmbeddings.lean#L25-L29

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearRelationMixedDensitiesIntegralsStatement
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureComplOpenGenericPStatement
import Definitions.hex_2c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationTopChernDensityEqFactorialMixedStatement
import Definitions.hex_47.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableLogNormSectionArithmeticVarietyStatement
import Definitions.hex_d6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchLogNormIntegralEqSumEmbeddings
import Theorems.hex_86.hex_d0.Thm_GlobalTheory_ModelCharts_injective_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
open GlobalTheory GlobalTheory.MixPolar

theorem GlobalTheory.MixPolar.injective_emb {k : Type} [CommRing k] [IsDomain k] [Module.Finite ℤ k] (σ : k →+* ℂ) :
    Function.Injective σ := by sorry
