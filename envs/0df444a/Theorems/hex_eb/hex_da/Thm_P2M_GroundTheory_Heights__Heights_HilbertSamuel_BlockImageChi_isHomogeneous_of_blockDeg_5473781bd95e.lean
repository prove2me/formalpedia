-- Prove2me | Theorems.hex_eb.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_of_blockDeg_5473781bd95e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_of_blockDeg_5473781bd95e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:28.981795+00:00
-- url     : https://prove2.me/theorems/ebda460f-bc0b-56ee-a6e9-c858ed3d981b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous of block Deg 5473781bd95e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous of block
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous of block Deg 5473781bd95e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi is Homogeneous of block Deg 5473781bd95e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L65-L70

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_of_blockDeg_5473781bd95e {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) :
    f.IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«isHomogeneous_of_blockDeg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_of_blockDeg_5473781bd95e
