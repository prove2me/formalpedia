-- Prove2me | Theorems.hex_f0.hex_49.Thm_GlobalTheory_JointHarm_parts_omAct
-- name    : GlobalTheory.JointHarm.parts_omAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:48:57.926265+00:00
-- url     : https://prove2.me/theorems/f049c38c-7776-4cb3-9a03-54d859f6a9a9
-- title:
--   Joint Harm: parts om Act
-- statement:
--   The Joint Harm construction uses the parts om Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L201-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L201-L204

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.parts_omAct {M : Matrix (Ln p q r s) (Ln p q r s) ℂ} (h : Odd' M) (P : Pol p q r s) :
    plusPart (omAct p q r s M) P = upOp M P ∧ minusPart (omAct p q r s M) P = dnOp M P := by sorry
