-- Prove2me | Theorems.hex_fe.hex_95.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:11.156074+00:00
-- url     : https://prove2.me/theorems/fe95f7b7-bc5c-5da6-b9d5-1b4ccee9326a
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term shift 33642cd45f9e: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term shift 33642cd45f9e
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term shift 33642cd45f9e construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term shift 33642cd45f9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L127-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L127-L140

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e {N m : ℕ} (hm : (m : ℂ) ≠ 0) (F : P.Fn) (u v u₀ v₀ : Fin P.g → ℤ)
    (z : Fin P.g → ℂ) :
    term P N m F u v (z + (m : ℂ)⁻¹ • P.latVec u₀ v₀) =
      P.autL N u₀ v₀ ((m : ℂ) • z) * term P N m F (u + u₀) (v + v₀) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«term_shift» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e
