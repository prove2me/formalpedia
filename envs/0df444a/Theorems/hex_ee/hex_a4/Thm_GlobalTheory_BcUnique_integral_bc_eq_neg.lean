-- Prove2me | Theorems.hex_ee.hex_a4.Thm_GlobalTheory_BcUnique_integral_bc_eq_neg
-- name    : GlobalTheory.BcUnique.integral_bc_eq_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:40.54867+00:00
-- url     : https://prove2.me/theorems/eea44e74-7c26-50cf-9995-a1cbaaa0b398
-- title:
--   Bc Unique: integral bc eq neg
-- statement:
--   The Bc Unique construction uses the integral bc eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBottChernShortExact.lean#L56-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBottChernShortExact.lean#L56-L84

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZero
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelStatement
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbarStatement
import Definitions.hex_ca.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplitStatement
import Definitions.hex_eb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralConstantFamilyStatement
import Definitions.hex_60.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormRealStatement
import Definitions.hex_78.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBottChernFormStatement
import Definitions.hex_3b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormPullbackStatement
import Definitions.hex_50.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZeroStatement
import Definitions.hex_c3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernMeasureStatement
import Definitions.hex_a4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSequenceOfShortExactStatement
import Definitions.hex_30.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernShortExact
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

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
open GlobalTheory GlobalTheory.BcUnique
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder

theorem GlobalTheory.BcUnique.integral_bc_eq_neg {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (A : HolAtlas M 1) {r s : ℕ} (B : BottChern)
    (T : HermSeq A r s) (hT : IsInduced T) : A.integral (B.bc T) = -A.integral (bcFld T) := by sorry
