-- Prove2me | Theorems.hex_ed.hex_43.Thm_GlobalTheory_FrobeniusDefect_smul_cancel
-- name    : GlobalTheory.FrobeniusDefect.smul_cancel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:23.4348+00:00
-- url     : https://prove2.me/theorems/ed438868-d6dd-43bd-b710-1325f9cc9a7d
-- title:
--   Frobenius Defect: smul cancel
-- statement:
--   The Frobenius Defect construction uses the smul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L22-L27

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.FrobeniusDefect.smul_cancel {c : R} (hc : ∀ x : R, c * x = 0 → x = 0)
    {M N : Matrix (Fin d) (Fin d) R} (h : c • M = c • N) : M = N := by sorry
