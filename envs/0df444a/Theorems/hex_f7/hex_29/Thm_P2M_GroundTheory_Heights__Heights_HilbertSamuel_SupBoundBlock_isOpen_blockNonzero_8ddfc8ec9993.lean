-- Prove2me | Theorems.hex_f7.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_isOpen_blockNonzero_8ddfc8ec9993
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_isOpen_blockNonzero_8ddfc8ec9993
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:31.06379+00:00
-- url     : https://prove2.me/theorems/f729ca0b-d4b8-5039-a468-8310924af07f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block is Open block Nonzero 8ddfc8ec9993: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block is Open block Nonzero 8ddfc8ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block is Open block Nonzero 8ddfc8ec9993 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block is Open block Nonzero 8ddfc8ec9993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L47-L50

import Mathlib
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_isOpen_blockNonzero_8ddfc8ec9993 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundBlock».«isOpen_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_isOpen_blockNonzero_8ddfc8ec9993
