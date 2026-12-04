-- Prove2me | Theorems.hex_ed.hex_95.Thm_P2M_GroundTheory_Heights__Theta_partialFourierPi_sumElim_17c95bab9338
-- name    : P2M_GroundTheory_Heights__Theta_partialFourierPi_sumElim_17c95bab9338
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:04:33.610906+00:00
-- url     : https://prove2.me/theorems/ed95d8d7-7586-547e-a89e-1cd306e3d392
-- title:
--   P2 M Ground Theory Heights  Theta partial Fourier Pi sum Elim 17c95bab9338: P2 M Ground Theory Heights  Theta partial Fourier Pi sum Elim 17c95bab9338
-- statement:
--   The P2 M Ground Theory Heights  Theta partial Fourier Pi sum Elim 17c95bab9338 construction uses the P2 M Ground Theory Heights  Theta partial Fourier Pi sum Elim 17c95bab9338 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L109-L110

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

theorem P2M_GroundTheory_Heights__Theta_partialFourierPi_sumElim_17c95bab9338 (F : ((ι ⊕ κ) → 𝔸[K]) → ℂ) (a : ι → 𝔸[K]) (η : κ → 𝔸[K]) :
    partialFourierPi F (Sum.elim a η) = adelicFourierPi K (fun y ↦ F (Sum.elim a y)) η := by sorry

alias «GroundTheory».«Heights₂».«Theta».«partialFourierPi_sumElim» := P2M_GroundTheory_Heights__Theta_partialFourierPi_sumElim_17c95bab9338
