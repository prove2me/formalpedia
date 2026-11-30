-- Prove2me | Theorems.hex_f8.hex_00.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:12.331249+00:00
-- url     : https://prove2.me/theorems/f800da87-933f-5fdb-b029-b631df669bfd
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec smul 3c618168d1a7: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec smul 3c618168d1a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec smul 3c618168d1a7 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec smul 3c618168d1a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L33-L35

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7 (m : ℕ) (u v : Fin P.g → ℤ) :
    P.latVec ((m : ℤ) • u) ((m : ℤ) • v) = (m : ℂ) • P.latVec u v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«latVec_smul» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7
