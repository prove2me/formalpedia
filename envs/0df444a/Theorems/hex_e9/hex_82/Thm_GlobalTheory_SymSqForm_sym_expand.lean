-- Prove2me | Theorems.hex_e9.hex_82.Thm_GlobalTheory_SymSqForm_sym_expand
-- name    : GlobalTheory.SymSqForm.sym_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:19.297421+00:00
-- url     : https://prove2.me/theorems/e9821e2e-74d1-4dcc-b25e-c709ad293220
-- title:
--   Sym Sq Form: sym expand
-- statement:
--   The Sym Sq Form construction uses the sym expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L176-L181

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

theorem GlobalTheory.SymSqForm.sym_expand (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.IsSymm) :
    Z = ∑ i, ∑ j, (Z i j / 2) • Q (e i) (e j) := by sorry
