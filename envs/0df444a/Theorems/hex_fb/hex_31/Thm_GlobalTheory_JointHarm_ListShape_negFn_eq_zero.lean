-- Prove2me | Theorems.hex_fb.hex_31.Thm_GlobalTheory_JointHarm_ListShape_negFn_eq_zero
-- name    : GlobalTheory.JointHarm.ListShape.negFn_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:24:00.102989+00:00
-- url     : https://prove2.me/theorems/fb319973-0298-5f8a-ae9c-64ddcca09604
-- title:
--   List Shape: neg Fn eq zero
-- statement:
--   The List Shape construction uses the neg Fn eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L17-L19

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ListShape

theorem GlobalTheory.JointHarm.ListShape.negFn_eq_zero {y : List ℤ} {i : ℕ} (h : y.length ≤ i) : negFn y i = 0 := by sorry
