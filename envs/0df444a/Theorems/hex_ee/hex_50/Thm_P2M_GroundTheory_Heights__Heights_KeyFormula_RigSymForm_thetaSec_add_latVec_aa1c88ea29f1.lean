-- Prove2me | Theorems.hex_ee.hex_50.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_thetaSec_add_latVec_aa1c88ea29f1
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_thetaSec_add_latVec_aa1c88ea29f1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:06.078697+00:00
-- url     : https://prove2.me/theorems/ee500497-d5a1-5a95-8b87-a2f727c7de11
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form theta Sec add lat Vec aa1c88ea29f1: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form theta Sec add lat Vec aa1c88ea29f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form theta Sec add lat Vec aa1c88ea29f1 construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form theta Sec add lat Vec aa1c88ea29f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L15-L20

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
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
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_thetaSec_add_latVec_aa1c88ea29f1 {N : ℕ} {f : P.Fn} (hf : f ∈ thetaSec P.pt P.ch N)
    (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) : f (w + P.latVec u v) = P.autL N u v w * f w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«thetaSec_add_latVec» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_thetaSec_add_latVec_aa1c88ea29f1
