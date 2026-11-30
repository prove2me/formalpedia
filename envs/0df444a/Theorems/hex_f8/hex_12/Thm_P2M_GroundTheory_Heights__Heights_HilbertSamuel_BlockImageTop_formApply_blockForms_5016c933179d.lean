-- Prove2me | Theorems.hex_f8.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_formApply_blockForms_5016c933179d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_formApply_blockForms_5016c933179d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:29.696802+00:00
-- url     : https://prove2.me/theorems/f812b1ec-adc8-5f47-b2f9-cbe6f41afc1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top form Apply block Forms 5016c933179d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top form Apply block Forms 5016c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top form Apply block Forms 5016c933179d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top form Apply block Forms 5016c933179d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L68-L71

import Mathlib
import Definitions.hex_6b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageTop
import Definitions.hex_00.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphChangeOfModel
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageTop
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_formApply_blockForms_5016c933179d (k₀ : K) (M : Matrix (Ix κ) (ι k₀) ℤ) (z : (Σ k, ι k) → ℂ) :
    formApply (blockForms k₀ M) z = blockMapC k₀ M z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageTop».«formApply_blockForms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_formApply_blockForms_5016c933179d
