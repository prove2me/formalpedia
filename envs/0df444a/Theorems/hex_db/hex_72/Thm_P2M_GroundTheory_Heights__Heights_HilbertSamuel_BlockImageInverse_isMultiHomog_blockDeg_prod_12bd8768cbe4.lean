-- Prove2me | Theorems.hex_db.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_prod_12bd8768cbe4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_prod_12bd8768cbe4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:19:59.185596+00:00
-- url     : https://prove2.me/theorems/db72ad94-a9d6-5db2-8be9-759904a61257
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg prod 12bd8768cbe4: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg prod 12bd8768cbe4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog block Deg prod 12bd8768cbe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L127-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L127-L134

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_prod_12bd8768cbe4 [DecidableEq K] {k₀ : K} {α : Type*} (s : Finset α) {f : α → MRing ι}
    {n : α → ℕ} (hf : ∀ t ∈ s, IsMultiHomog (f t) (blockDeg k₀ (n t))) :
    IsMultiHomog (∏ t ∈ s, f t) (blockDeg k₀ (∑ t ∈ s, n t)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«isMultiHomog_blockDeg_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_blockDeg_prod_12bd8768cbe4
