-- Prove2me | Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:02.029802+00:00
-- url     : https://prove2.me/theorems/f4d47a44-9f86-48bc-9850-9de3a32ef159
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS mem S of s eq zero b74817e2ce94: P2 M Ground Theory Heights  Heights Effective HS mem S of s eq zero b74817e2ce94
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS mem S of s eq zero b74817e2ce94 construction uses the P2 M Ground Theory Heights  Heights Effective HS mem S of s eq zero b74817e2ce94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOne.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOne.lean#L22-L33

import Mathlib
import Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
import Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_ea.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94 {X : EmbDatum 1} (Z : ZeroDatum X) {j : Fin X.A.n} {x : X.U}
    (hx : x ∈ (X.A.chart j).source) (h0 : Z.s 0 j x = 0) : x ∈ Z.S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«mem_S_of_s_eq_zero» := P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94
