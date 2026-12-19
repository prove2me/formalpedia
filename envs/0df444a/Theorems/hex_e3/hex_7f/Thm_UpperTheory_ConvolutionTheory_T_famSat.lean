-- Prove2me | Theorems.hex_e3.hex_7f.Thm_UpperTheory_ConvolutionTheory_T_famSat
-- name    : UpperTheory.ConvolutionTheory.T.famSat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:08:57.151107+00:00
-- url     : https://prove2.me/theorems/e37f2ac5-c039-55d3-8bbc-fc6358553104
-- title:
--   T: fam Sat
-- statement:
--   The T construction uses the fam Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/FamSat.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/FamSat.lean#L20-L34

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
import Definitions.hex_1c.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_LiftPow
import Definitions.hex_c6.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamSat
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
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Published UpperTheory.CBC PositivityTheory.RgJS

theorem UpperTheory.ConvolutionTheory.T.famSat :
    UpperTheory.ConvolutionTheory.T.FamSat := by sorry
