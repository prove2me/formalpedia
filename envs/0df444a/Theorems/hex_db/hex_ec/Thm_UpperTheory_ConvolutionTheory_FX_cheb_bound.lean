-- Prove2me | Theorems.hex_db.hex_ec.Thm_UpperTheory_ConvolutionTheory_FX_cheb_bound
-- name    : UpperTheory.ConvolutionTheory.FX.cheb_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:19:14.75546+00:00
-- url     : https://prove2.me/theorems/dbece4c4-f1d2-5cd0-ad44-51b64a29d7b4
-- title:
--   FX: cheb bound
-- statement:
--   The FX construction uses the cheb bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/ChebBd.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/ChebBd.lean#L9-L45

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
import Definitions.hex_dd.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx
open scoped ContDiff

theorem UpperTheory.ConvolutionTheory.FX.cheb_bound :
    ∀ (η : ℝ) (m : ℕ), 0 < η → η ≤ 1 → (∀ a ∈ Set.Icc 0 η, |cheb η m a| ≤ 1) ∧ (∀ a ∈ Set.Icc (0 : ℝ) 1, |cheb η m a| ≤ (4 / η) ^ m) ∧ ∃ q : Polynomial ℝ, q.natDegree ≤ m ∧ ∀ a, q.eval a = cheb η m a := by sorry
