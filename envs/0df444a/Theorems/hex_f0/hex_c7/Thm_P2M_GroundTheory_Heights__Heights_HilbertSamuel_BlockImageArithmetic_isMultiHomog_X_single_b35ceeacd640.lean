-- Prove2me | Theorems.hex_f0.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_isMultiHomog_X_single_b35ceeacd640
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_isMultiHomog_X_single_b35ceeacd640
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:32.185756+00:00
-- url     : https://prove2.me/theorems/f0c72c8d-bed9-513f-a083-c4077423e637
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic is Multi Homog X single b35ceeacd640: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic is Multi Homog X single b35ceeacd640 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic is Multi Homog X single b35ceeacd640 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L63-L77

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_isMultiHomog_X_single_b35ceeacd640 [DecidableEq K] (p : Σ k, ι k) :
    IsMultiHomog (X p : MRing ι) (fun k ↦ if k = p.1 then 1 else 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageArithmetic».«isMultiHomog_X_single» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_isMultiHomog_X_single_b35ceeacd640
