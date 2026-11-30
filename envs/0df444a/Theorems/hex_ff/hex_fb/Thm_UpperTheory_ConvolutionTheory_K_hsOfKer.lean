-- Prove2me | Theorems.hex_ff.hex_fb.Thm_UpperTheory_ConvolutionTheory_K_hsOfKer
-- name    : UpperTheory.ConvolutionTheory.K.hsOfKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:40.929957+00:00
-- url     : https://prove2.me/theorems/fffbbaf6-6fda-4420-9ff0-5f80e14ffa67
-- title:
--   K: hs Of Ker
-- statement:
--   The K construction uses the hs Of Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/HsOfKer.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/HsOfKer.lean#L28-L46

import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_12.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_HsOfKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.hsOfKer :
    ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
      (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (k : X → Lp ℂ 2 ν), MemLp k 2 ν →
      (∀ φ, (A φ : X → ℂ) =ᵐ[ν] fun x => ⟪k x, φ⟫_ℂ) → IsHilbertSchmidt A := by sorry
