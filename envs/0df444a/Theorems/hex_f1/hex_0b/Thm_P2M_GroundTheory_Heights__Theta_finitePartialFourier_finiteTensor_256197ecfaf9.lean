-- Prove2me | Theorems.hex_f1.hex_0b.Thm_P2M_GroundTheory_Heights__Theta_finitePartialFourier_finiteTensor_256197ecfaf9
-- name    : P2M_GroundTheory_Heights__Theta_finitePartialFourier_finiteTensor_256197ecfaf9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:58.540104+00:00
-- url     : https://prove2.me/theorems/f10bb08f-5316-5b4a-b5a7-dcf254d3ff47
-- title:
--   P2 M Ground Theory Heights  Theta finite Partial Fourier finite Tensor 256197ecfaf9: P2 M Ground Theory Heights  Theta finite Partial Fourier finite Tensor 256197ecfaf9
-- statement:
--   The P2 M Ground Theory Heights  Theta finite Partial Fourier finite Tensor 256197ecfaf9 construction uses the P2 M Ground Theory Heights  Theta finite Partial Fourier finite Tensor 256197ecfaf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L54-L65

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem P2M_GroundTheory_Heights__Theta_finitePartialFourier_finiteTensor_256197ecfaf9 (h : (ι ⊕ κ) → 𝔸ᶠ[K] → ℂ) :
    finitePartialFourier (finiteTensor h) =
      finiteTensor (Sum.elim (fun i ↦ h (.inl i)) fun k ↦ finiteFourier K (h (.inr k))) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finitePartialFourier_finiteTensor» := P2M_GroundTheory_Heights__Theta_finitePartialFourier_finiteTensor_256197ecfaf9
