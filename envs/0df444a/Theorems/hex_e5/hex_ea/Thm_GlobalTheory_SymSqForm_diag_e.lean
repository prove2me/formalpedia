-- Prove2me | Theorems.hex_e5.hex_ea.Thm_GlobalTheory_SymSqForm_diag_e
-- name    : GlobalTheory.SymSqForm.diag_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:55.482556+00:00
-- url     : https://prove2.me/theorems/e5ea2cae-4345-4e97-ba58-02ff44e16abb
-- title:
--   Sym Sq Form: diag e
-- statement:
--   The Sym Sq Form construction uses the diag e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L70-L71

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
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}

theorem GlobalTheory.SymSqForm.diag_e (d : Fin n → ℂ) (i : Fin n) : diagonal d *ᵥ e i = d i • e i := by sorry
