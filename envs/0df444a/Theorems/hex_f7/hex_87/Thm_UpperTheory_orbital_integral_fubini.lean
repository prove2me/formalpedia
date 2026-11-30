-- Prove2me | Theorems.hex_f7.hex_87.Thm_UpperTheory_orbital_integral_fubini
-- name    : UpperTheory.orbital_integral_fubini
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:38:23.106283+00:00
-- url     : https://prove2.me/theorems/f7872a37-fd2d-54b5-9933-ef6724eadc06
-- title:
--   Upper Theory: orbital integral fubini
-- statement:
--   The Upper Theory construction uses the orbital integral fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OrbitalIntegralFubini.lean#L8-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OrbitalIntegralFubini.lean#L8-L76

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_bb.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_NormEx
import Definitions.hex_7e.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
import Definitions.hex_8d.hex_53.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotFub
import Definitions.hex_9c.hex_57.Def_Development_AutomorphicArithmetic_AdelicQuotients_OrbitalIntegralFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory Pointwise

theorem UpperTheory.orbital_integral_fubini :
    Fub := by sorry
