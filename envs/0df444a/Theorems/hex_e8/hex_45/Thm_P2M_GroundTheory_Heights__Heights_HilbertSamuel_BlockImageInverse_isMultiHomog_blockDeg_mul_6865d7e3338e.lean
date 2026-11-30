-- Prove2me | Theorems.hex_e8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_mul_6865d7e3338e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_mul_6865d7e3338e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:19:58.781025+00:00
-- url     : https://prove2.me/theorems/e845edc8-b081-5a78-9172-622c3ef6ed96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg mul 6865d7e3338e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg mul 6865d7e3338e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg mul 6865d7e3338e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L118-L125

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_mul_6865d7e3338e [DecidableEq K] {k₀ : K} {f g : MRing ι} {n m : ℕ}
    (hf : IsMultiHomog f (blockDeg k₀ n)) (hg : IsMultiHomog g (blockDeg k₀ m)) :
    IsMultiHomog (f * g) (blockDeg k₀ (n + m)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«isMultiHomog_blockDeg_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_mul_6865d7e3338e
