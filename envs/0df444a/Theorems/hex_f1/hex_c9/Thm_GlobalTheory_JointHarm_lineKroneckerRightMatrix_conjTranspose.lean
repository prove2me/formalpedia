-- Prove2me | Theorems.hex_f1.hex_c9.Thm_GlobalTheory_JointHarm_lineKroneckerRightMatrix_conjTranspose
-- name    : GlobalTheory.JointHarm.lineKroneckerRightMatrix_conjTranspose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:23:06.962916+00:00
-- url     : https://prove2.me/theorems/f1c9fd58-4bf8-564b-8ac2-e8a9a010c6eb
-- title:
--   Joint Harm: line Kronecker Right Matrix conj Transpose
-- statement:
--   The Joint Harm construction uses the line Kronecker Right Matrix conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L285-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L285-L289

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

theorem GlobalTheory.JointHarm.lineKroneckerRightMatrix_conjTranspose (Z : Mat r s) :
    kron2 p q Z = (kron2 p q Z.conjTranspose).conjTranspose := by sorry
