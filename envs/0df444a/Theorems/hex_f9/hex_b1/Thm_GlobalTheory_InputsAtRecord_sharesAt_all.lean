-- Prove2me | Theorems.hex_f9.hex_b1.Thm_GlobalTheory_InputsAtRecord_sharesAt_all
-- name    : GlobalTheory.InputsAtRecord.sharesAt_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:48:21.834208+00:00
-- url     : https://prove2.me/theorems/f9b1ab1e-64a0-5303-9807-4fb5c0b46abe
-- title:
--   Inputs At Record: shares At all
-- statement:
--   The Inputs At Record construction uses the shares At all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIndexBoundHypothesesWithNetAllValuedPoints.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIndexBoundHypothesesWithNetAllValuedPoints.lean#L66-L77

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
import Theorems.hex_c0.hex_08.Thm_GlobalTheory_NoCommonZeroCompare_IsQuad_cc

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

theorem GlobalTheory.InputsAtRecord.sharesAt_all (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp)
    (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ) (EX : ErrX D) (p : ℕ) (S : Scal (recB h.toLawsCore))
    (nus : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO) → ℝ) (hPar : ParOK T EX p j)
    (hP : PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0)
    (hH : HypC large₂ (recPJ h j hj) H C2 A2 7 0 CT S ka wL wF Tn nP nW h0 nus) (hLat : LatAt (recB h.toLawsCore) j ka)
    (G : GlobalFamilyData (recPJ h j hj) ka wL wF) (hG : GenOK h j hj large₂ G S (cc D large₂ C2 A2 7 wL))
    (hE : j < D.R.m → EtaOK h j hj large₂ wL G.iet G.et) (Sh : Set ((recB h.toLawsCore).Cusp j wF))
    (hSh : Submodule.span (recB h.toLawsCore).KO Sh = ⊤) : SharesAt G S Tn (cc D large₂ C2 A2 7 wL) Sh := by sorry
