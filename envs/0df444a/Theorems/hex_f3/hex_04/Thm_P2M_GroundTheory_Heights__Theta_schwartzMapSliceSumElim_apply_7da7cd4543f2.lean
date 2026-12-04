-- Prove2me | Theorems.hex_f3.hex_04.Thm_P2M_GroundTheory_Heights__Theta_schwartzMapSliceSumElim_apply_7da7cd4543f2
-- name    : P2M_GroundTheory_Heights__Theta_schwartzMapSliceSumElim_apply_7da7cd4543f2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:17.721123+00:00
-- url     : https://prove2.me/theorems/f3044aea-c242-551b-9134-c532ea46d8df
-- title:
--   P2 M Ground Theory Heights  Theta schwartz Map Slice Sum Elim apply 7da7cd4543f2: P2 M Ground Theory Heights  Theta schwartz Map Slice Sum Elim apply 7da7cd4543f2
-- statement:
--   The P2 M Ground Theory Heights  Theta schwartz Map Slice Sum Elim apply 7da7cd4543f2 construction uses the P2 M Ground Theory Heights  Theta schwartz Map Slice Sum Elim apply 7da7cd4543f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L57-L58

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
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
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_schwartzMapSliceSumElim_apply_7da7cd4543f2 (c : ι → mixedSpace K) (φ : 𝓢((ι ⊕ κ) → mixedSpace K, ℂ))
    (u : κ → mixedSpace K) : schwartzMapSliceSumElim c φ u = φ (Sum.elim c u) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«schwartzMapSliceSumElim_apply» := P2M_GroundTheory_Heights__Theta_schwartzMapSliceSumElim_apply_7da7cd4543f2
