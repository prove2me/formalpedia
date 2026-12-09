-- Prove2me | Theorems.hex_fb.hex_02.Thm_GlobalTheory_InputsAtRecord_tiedEt_of_etaOK
-- name    : GlobalTheory.InputsAtRecord.tiedEt_of_etaOK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:44:13.343308+00:00
-- url     : https://prove2.me/theorems/fb028f26-d17f-5c7c-bd96-6bc7e9d1faed
-- title:
--   Inputs At Record: tied Et of eta OK
-- statement:
--   The Inputs At Record construction uses the tied Et of eta OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIndexBoundHypothesesWithNetAllValuedPoints.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIndexBoundHypothesesWithNetAllValuedPoints.lean#L49-L51

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharactersStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedBoundForRunScalarsStatement
import Definitions.hex_ae.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditionsStatement
import Definitions.hex_26.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGeneratorsStatement
import Definitions.hex_00.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunHypothesesFormsScalarsOfParameterConditionsStatement
import Definitions.hex_c6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralFormsLogSupNormLowerBoundAbsoluteStatement
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNetDimensionAndPointCountBound
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Definitions.hex_dc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPrimeDataCurveLiftingHeightBoundsStatement
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecursivePageLatticeBoundStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesIndefiniteLiftIndexStatement
import Definitions.hex_a9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndexStatement
import Definitions.hex_27.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIndexBoundHypothesesWithNetAllValuedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InputsAtRecord

theorem GlobalTheory.InputsAtRecord.tiedEt_of_etaOK {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData (recPJ h j hj) ka wL wF) (hE : j < D.R.m → EtaOK h j hj large₂ wL G.iet G.et) : G.TiedEt large₂ 200000 2 := by sorry
