-- Prove2me | Theorems.hex_e3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:41.480374+00:00
-- url     : https://prove2.me/theorems/e308b46b-6ed4-5312-b2a6-551447964e73
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec add f3bcaccae2d9: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec add f3bcaccae2d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec add f3bcaccae2d9 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec add f3bcaccae2d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L15-L16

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9 {g : ℕ} (u v : Fin g → ℤ) : intVec (u + v) = intVec u + intVec v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«intVec_add» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9
