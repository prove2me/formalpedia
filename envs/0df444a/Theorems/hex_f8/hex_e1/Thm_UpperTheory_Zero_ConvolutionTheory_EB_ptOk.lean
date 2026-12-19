-- Prove2me | Theorems.hex_f8.hex_e1.Thm_UpperTheory_Zero_ConvolutionTheory_EB_ptOk
-- name    : UpperTheory.Zero.ConvolutionTheory.EB.ptOk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:38:09.646827+00:00
-- url     : https://prove2.me/theorems/f8e11c53-b343-52b9-8fa1-d28fceb1a00d
-- title:
--   EB: pt Ok
-- statement:
--   The EB construction uses the pt Ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/FiniteAdelicEstimates/MultOfKer.lean#L37-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/FiniteAdelicEstimates/MultOfKer.lean#L37-L62

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_0a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ImportsAlt
import Definitions.hex_d8.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_BlkGrowth
import Definitions.hex_91.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_MultOfKer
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
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.Zero UpperTheory.Zero.ConvolutionTheory UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH

theorem UpperTheory.Zero.ConvolutionTheory.EB.ptOk : PtOk := by sorry
