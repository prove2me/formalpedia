-- Prove2me | Theorems.hex_eb.hex_c7.Thm_GlobalTheory_SymSqForm_Q_smul_left
-- name    : GlobalTheory.SymSqForm.Q_smul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:28:20.359856+00:00
-- url     : https://prove2.me/theorems/ebc7c5c3-fc93-4ab8-a3ab-36cfca5b1f0c
-- title:
--   Sym Sq Form: Q smul left
-- statement:
--   The Sym Sq Form construction uses the Q smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L22-L23

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}

theorem GlobalTheory.SymSqForm.Q_smul_left (a : ℂ) (x y : Fin n → ℂ) : Q (a • x) y = a • Q x y := by sorry
