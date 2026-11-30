-- Prove2me | Theorems.hex_ec.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBK_GermBlockL2_propG
-- name    : Formalism.FourierDecayAlt.P.PBK.GermBlockL2.propG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:00:03.436136+00:00
-- url     : https://prove2.me/theorems/ec8f3030-bea4-47df-a8c1-09843096b69f
-- title:
--   Germ Block L2: prop G
-- statement:
--   The Germ Block L2 construction uses the prop G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermFibreKernels.lean#L98-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermFibreKernels.lean#L98-L178

import Definitions.hex_23.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRealisation
import Definitions.hex_44.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermFibreKernels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {μ : Measure ℂ} {Y : Finset ι} {U A : ι × ℂ → ℂ → H} {N : ℂ → ι → ι → ℂ}

theorem Formalism.FourierDecayAlt.P.PBK.GermBlockL2.propG [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] (hG : GermBlockL2 μ Y U A N) :
    (∀ Xs : Finset ℂ, (∀ x ∈ Xs, x ≠ 0) →
      KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (gramL μ U U) (gramL μ U A) (gramL μ A A)) ∧
    (∃ B' : ℝ, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖gramL μ A A (h, x) (h, x)‖ ≤ B') ∧
    ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
      Tendsto (fun x => gramL μ A A (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (N σ h h')) ∧
      Tendsto (fun x => gramL μ U A (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (N σ h h')) ∧
      Tendsto (fun x => conj (gramL μ U A (h', x + σ) (h, x))) (cocompact ℂ) (𝓝 (N σ h h')) := by sorry
