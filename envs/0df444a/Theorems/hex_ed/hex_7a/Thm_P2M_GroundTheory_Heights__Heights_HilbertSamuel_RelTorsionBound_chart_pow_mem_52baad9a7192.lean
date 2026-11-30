-- Prove2me | Theorems.hex_ed.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_chart_pow_mem_52baad9a7192
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_chart_pow_mem_52baad9a7192
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:58.924504+00:00
-- url     : https://prove2.me/theorems/ed7a978c-fa2b-53d5-b909-2f9d3ef2687a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound chart pow mem 52baad9a7192: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound chart pow mem 52baad9a7192
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound chart pow mem 52baad9a7192 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound chart pow mem 52baad9a7192 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L84-L88

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_chart_pow_mem_52baad9a7192 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (N : ℕ) :
    (∏ k, y ⟨k, c k⟩) ^ N ∈ relSecM R y (fun _ => N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«chart_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_chart_pow_mem_52baad9a7192
