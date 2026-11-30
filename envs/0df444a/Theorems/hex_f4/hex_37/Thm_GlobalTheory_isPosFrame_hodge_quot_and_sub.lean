-- Prove2me | Theorems.hex_f4.hex_37.Thm_GlobalTheory_isPosFrame_hodge_quot_and_sub
-- name    : GlobalTheory.isPosFrame_hodge_quot_and_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:00.682452+00:00
-- url     : https://prove2.me/theorems/f437153f-0255-57e1-ad98-e2283523211c
-- title:
--   Global Theory: is Pos Frame hodge quot and sub
-- statement:
--   The Global Theory construction uses the is Pos Frame hodge quot and sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameGramPositive.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameGramPositive.lean#L9-L25

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_25.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory

theorem GlobalTheory.isPosFrame_hodge_quot_and_sub : ∀ (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ),
    IsHodgeFrame U ψ → 0 < a → 0 < b →
      IsPosFrame U (fun x => (a : ℂ) • quotGram (ψ x)) ∧
        IsPosFrame U (fun x => (b : ℂ) • -subGram (ψ x)) := by sorry
