-- Prove2me | Theorems.hex_fb.hex_99.Thm_UpperTheory_ConvolutionTheory_R_partB_of_decomposition
-- name    : UpperTheory.ConvolutionTheory.R.partB_of_decomposition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:15:14.25098+00:00
-- url     : https://prove2.me/theorems/fb99a5c4-7e43-5b9a-b650-30bd8c406669
-- title:
--   R: part B of decomposition
-- statement:
--   The R construction uses the part B of decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/PartBOfDecomposition.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/PartBOfDecomposition.lean#L43-L99

import Definitions.hex_74.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_SumSatUnit
import Definitions.hex_1a.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_BcSumD
import Definitions.hex_ec.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_LocRoots
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
import Definitions.hex_7e.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_PartBOfDecomposition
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
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep PositivityTheory.RgJS PositivityTheory.Rg.Tf.ChR
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
open Pb2

theorem UpperTheory.ConvolutionTheory.R.partB_of_decomposition : Decomp → PartB := by sorry
