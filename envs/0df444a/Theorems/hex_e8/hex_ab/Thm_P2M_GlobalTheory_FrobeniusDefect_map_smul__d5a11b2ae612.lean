-- Prove2me | Theorems.hex_e8.hex_ab.Thm_P2M_GlobalTheory_FrobeniusDefect_map_smul__d5a11b2ae612
-- name    : P2M_GlobalTheory_FrobeniusDefect_map_smul__d5a11b2ae612
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:22.229829+00:00
-- url     : https://prove2.me/theorems/e8abee54-6bcc-5498-96aa-d3b1ab5b9025
-- title:
--   P2 M Global Theory Frobenius Defect map smul  d5a11b2ae612: P2 M Global Theory Frobenius Defect map smul  d5a11b2ae612
-- statement:
--   The P2 M Global Theory Frobenius Defect map smul  d5a11b2ae612 construction uses the P2 M Global Theory Frobenius Defect map smul  d5a11b2ae612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L60-L63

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

theorem P2M_GlobalTheory_FrobeniusDefect_map_smul__d5a11b2ae612 (f : R →+* R) (c : R) (M : Matrix (Fin d) (Fin d) R) :
    (c • M).map f = f c • M.map f := by sorry

alias «GlobalTheory».«FrobeniusDefect».«map_smul'» := P2M_GlobalTheory_FrobeniusDefect_map_smul__d5a11b2ae612
