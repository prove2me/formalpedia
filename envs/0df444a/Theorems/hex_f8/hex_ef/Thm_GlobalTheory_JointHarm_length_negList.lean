-- Prove2me | Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
-- name    : GlobalTheory.JointHarm.length_negList
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:47:30.675971+00:00
-- url     : https://prove2.me/theorems/f8ef8dd0-a35a-4db7-bf44-3b4ace69a0a9
-- title:
--   Joint Harm: length neg List
-- statement:
--   The Joint Harm construction uses the length neg List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L33-L34

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm

theorem GlobalTheory.JointHarm.length_negList (β : ℕ → ℕ) (t : ℕ) : (negList β t).length = t := by sorry
