-- Prove2me | Theorems.hex_dd.hex_18.Thm_P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0
-- name    : P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:44.989188+00:00
-- url     : https://prove2.me/theorems/dd18d378-2d7d-5f1b-a952-353287e94d08
-- title:
--   P2 M Ground Theory Heights  Heights cons Zero zero 4593d90907d0: P2 M Ground Theory Heights  Heights cons Zero zero 4593d90907d0
-- statement:
--   The P2 M Ground Theory Heights  Heights cons Zero zero 4593d90907d0 construction uses the P2 M Ground Theory Heights  Heights cons Zero zero 4593d90907d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L31-L31

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0 {r : ℕ} (y : Fin r → 𝓞 K) : consZero r y 0 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«consZero_zero» := P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0
