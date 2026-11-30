-- Prove2me | Theorems.hex_f7.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:49.811927+00:00
-- url     : https://prove2.me/theorems/f7778c31-2e70-56e5-a99d-8978329f1357
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval back f318c9a4255d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval back f318c9a4255d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval back f318c9a4255d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval back f318c9a4255d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L163-L166

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix (Fin r)) ℤ}
  {x : Ix (Fin r) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d (h : IsBlockImage y k₀ M N x) (g : MvPolynomial (Ix (Fin r)) ℤ) :
    aeval y (back k₀ M g) = aeval x g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«aeval_back» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d
