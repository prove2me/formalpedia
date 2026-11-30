-- Prove2me | Theorems.hex_e7.hex_a1.Thm_GlobalTheory_FlatTypeOneOne_per_re
-- name    : GlobalTheory.FlatTypeOneOne.per_re
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:27:56.615697+00:00
-- url     : https://prove2.me/theorems/e7a1b857-2b24-4375-a103-c098e3d1e7a9
-- title:
--   Flat Type One One: per re
-- statement:
--   The Flat Type One One construction uses the per re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L22-L25

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne

theorem GlobalTheory.FlatTypeOneOne.per_re {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fl g) :
    (fun i => (per τ u i).re) =
      (fun i => u (Sum.inl i)) ᵥ* τ.map Complex.re + fun i => u (Sum.inr i) := by sorry
