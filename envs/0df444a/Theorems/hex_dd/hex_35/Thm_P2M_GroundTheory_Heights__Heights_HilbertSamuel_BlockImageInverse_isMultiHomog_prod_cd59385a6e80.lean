-- Prove2me | Theorems.hex_dd.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:46.619616+00:00
-- url     : https://prove2.me/theorems/dd35f5a5-199f-595a-a82b-148664e27042
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog prod cd59385a6e80: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog prod cd59
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog prod cd59385a6e80 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse is Multi Homog prod cd59385a6e80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L63-L71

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80 {α : Type*} (s : Finset α) {f : α → MRing ι} {a : α → K → ℕ}
    (hf : ∀ t ∈ s, IsMultiHomog (f t) (a t)) : IsMultiHomog (∏ t ∈ s, f t) (∑ t ∈ s, a t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«isMultiHomog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_isMultiHomog_prod_cd59385a6e80
