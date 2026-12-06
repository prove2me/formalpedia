-- Prove2me | Theorems.hex_f9.hex_ea.Thm_P2M_PositivityTheory_SiegelWeilFormula_Tauto_incM_mul___4bd141f304b6
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Tauto_incM_mul___4bd141f304b6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:44.169593+00:00
-- url     : https://prove2.me/theorems/f9eac917-d18c-548b-816e-27cf7874c4a1
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Tauto inc M mul   4bd141f304b6: P2 M Positivity Theory Siegel Weil Formula Tauto inc M mul   4bd141f304b6
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Tauto inc M mul   4bd141f304b6 construction uses the P2 M Positivity Theory Siegel Weil Formula Tauto inc M mul   4bd141f304b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/PiInfInclR.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/PiInfInclR.lean#L30-L33

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicThetaSumSqParsevalSecondVariable
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_15.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_PiInfInclR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.kfour PositivityTheory.SiegelWeilFormula.Place

theorem P2M_PositivityTheory_SiegelWeilFormula_Tauto_incM_mul___4bd141f304b6 {α β γ : Type} [Fintype β] (X : Matrix α β E) (Z : Matrix β γ E) :
    incM F (X * Z) = incM F X * incM F Z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Tauto».«incM_mul''» := P2M_PositivityTheory_SiegelWeilFormula_Tauto_incM_mul___4bd141f304b6
