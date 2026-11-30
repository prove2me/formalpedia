-- Prove2me | Theorems.hex_e4.hex_21.Thm_GlobalTheory_JointHarm_minusPart_fockAct2_offDiagonal
-- name    : GlobalTheory.JointHarm.minusPart_fockAct2_offDiagonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:36.716978+00:00
-- url     : https://prove2.me/theorems/e421d4cd-3b5d-5a21-b140-d685e1a3622c
-- title:
--   Joint Harm: minus Part fock Act2 off Diagonal
-- statement:
--   The Joint Harm construction uses the minus Part fock Act2 off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L305-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L305-L314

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

theorem GlobalTheory.JointHarm.minusPart_fockAct2_offDiagonal {Z : Mat r s} (h : IsPC Z) (P : Pol p q r s) :
    minusPart (fockAct2 p q r s Z) P = ∑ a, ∑ c, ∑ d,
      if linePos ((a, c) : Ln p q r s) then 0 else -Z c d • pderiv (a, c) (pderiv (a, d) P) := by sorry
