-- Prove2me | Theorems.hex_de.hex_02.Thm_P2M_GroundTheory_Heights__Theta_finitePartialFourier_smul_489836fdb8df
-- name    : P2M_GroundTheory_Heights__Theta_finitePartialFourier_smul_489836fdb8df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:02.99855+00:00
-- url     : https://prove2.me/theorems/de0250ff-94e1-521c-ae5f-61c664888715
-- title:
--   P2 M Ground Theory Heights  Theta finite Partial Fourier smul 489836fdb8df: P2 M Ground Theory Heights  Theta finite Partial Fourier smul 489836fdb8df
-- statement:
--   The P2 M Ground Theory Heights  Theta finite Partial Fourier smul 489836fdb8df construction uses the P2 M Ground Theory Heights  Theta finite Partial Fourier smul 489836fdb8df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L76-L79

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

theorem P2M_GroundTheory_Heights__Theta_finitePartialFourier_smul_489836fdb8df (c : ℂ) (g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ) :
    finitePartialFourier (c • g) = c • finitePartialFourier g := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finitePartialFourier_smul» := P2M_GroundTheory_Heights__Theta_finitePartialFourier_smul_489836fdb8df
