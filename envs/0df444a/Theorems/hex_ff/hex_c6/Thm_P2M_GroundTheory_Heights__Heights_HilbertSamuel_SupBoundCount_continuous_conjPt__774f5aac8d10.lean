-- Prove2me | Theorems.hex_ff.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conjPt__774f5aac8d10
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conjPt__774f5aac8d10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:20.295721+00:00
-- url     : https://prove2.me/theorems/ffc6e71e-3546-577c-aa37-f034f2960784
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj Pt  774f5aac8d10: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj Pt  774f5aac8d10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj Pt  774f5aac8d10 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous conj Pt  774f5aac8d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L60-L61

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conjPt__774f5aac8d10 : Continuous (conjPt : ((Σ k, ι k) → ℂ) → (Σ k, ι k) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«continuous_conjPt'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_conjPt__774f5aac8d10
