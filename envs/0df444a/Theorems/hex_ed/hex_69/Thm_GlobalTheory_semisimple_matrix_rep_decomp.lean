-- Prove2me | Theorems.hex_ed.hex_69.Thm_GlobalTheory_semisimple_matrix_rep_decomp
-- name    : GlobalTheory.semisimple_matrix_rep_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:32.476648+00:00
-- url     : https://prove2.me/theorems/ed698a6f-dddb-419d-b771-620c97efd9c8
-- title:
--   Global Theory: semisimple matrix rep decomp
-- statement:
--   The Global Theory construction uses the semisimple matrix rep decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L83-L90

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem GlobalTheory.semisimple_matrix_rep_decomp : ∀ {k Γ : Type} [Field k] [Group Γ] {a : ℕ}
    (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → ∃ (n : ℕ) (Vs : Fin n → Submodule k (Fin a → k)),
      DirectSum.IsInternal Vs ∧ ∀ j, IsIrrSub ρ (Vs j) := by sorry
