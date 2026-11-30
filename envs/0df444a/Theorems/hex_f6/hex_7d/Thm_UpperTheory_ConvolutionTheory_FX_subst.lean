-- Prove2me | Theorems.hex_f6.hex_7d.Thm_UpperTheory_ConvolutionTheory_FX_subst
-- name    : UpperTheory.ConvolutionTheory.FX.subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:33.880058+00:00
-- url     : https://prove2.me/theorems/f67ddb55-85e0-5504-82aa-e6452e648fdb
-- title:
--   FX: subst
-- statement:
--   The FX construction uses the subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/LiftSingleAlt.lean#L19-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/LiftSingleAlt.lean#L19-L57

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.subst :
    PositivityTheory.Rg.Fx.Subst := by sorry
