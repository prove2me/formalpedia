-- Prove2me | Theorems.hex_fd.hex_9e.Thm_GlobalTheory_pencil_map_entry
-- name    : GlobalTheory.pencil_map_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:22.33534+00:00
-- url     : https://prove2.me/theorems/fd9e2cfa-0398-4c50-a487-a20d1efe428f
-- title:
--   Global Theory: pencil map entry
-- statement:
--   The Global Theory construction uses the pencil map entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PencilOptionEquivLeftRenameSome.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PencilOptionEquivLeftRenameSome.lean#L27-L31

import Mathlib
import Definitions.hex_24.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilOptionEquivLeftRenameSome
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.pencil_map_entry {τ : Type} (a b : MvPolynomial τ ℂ) :
    MvPolynomial.optionEquivLeft ℂ τ
      (MvPolynomial.X none * MvPolynomial.rename some a + MvPolynomial.rename some b) =
      Polynomial.X * Polynomial.C a + Polynomial.C b := by sorry
