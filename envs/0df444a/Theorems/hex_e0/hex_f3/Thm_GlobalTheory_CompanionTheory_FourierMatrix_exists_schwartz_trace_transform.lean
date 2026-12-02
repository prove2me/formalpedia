-- Prove2me | Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_trace_transform
-- name    : GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:41.581167+00:00
-- url     : https://prove2.me/theorems/e0f36c85-cbfc-5403-adcc-9dfeff941257
-- title:
--   Fourier Matrix: exists schwartz trace transform
-- statement:
--   The Fourier Matrix construction uses the exists schwartz trace transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFourierTransformMatrix.lean#L80-L94

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
import Definitions.hex_30.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierMatrix

theorem GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform :
    ∀ (m n : ℕ) (C s : ℂ), s ≠ 0 → ∀ φ : SchwartzMap (Fin m → Fin n → ℂ) ℂ,
      ∃ ψ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ⇑ψ = fun u => C * ∫ v : Fin m → Fin n → ℂ,
        Complex.exp (2 * Real.pi * Complex.I *
          ((s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re : ℂ)) * φ v := by sorry
