-- Prove2me | Theorems.hex_fa.hex_92.Thm_GlobalTheory_exists_finite_transcendenceBasis_in_family
-- name    : GlobalTheory.exists_finite_transcendenceBasis_in_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:22.49123+00:00
-- url     : https://prove2.me/theorems/fa92cfb5-76f7-58f2-927e-a8a211afd5c0
-- title:
--   Global Theory: exists finite transcendence Basis in family
-- statement:
--   The Global Theory construction uses the exists finite transcendence Basis in family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranscendenceBasisAlgebraic.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranscendenceBasisAlgebraic.lean#L6-L41

import Mathlib
import Definitions.hex_bc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranscendenceBasisAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_finite_transcendenceBasis_in_family :
    ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (m : ℕ) (a : Fin m → C),
      ∃ (d : ℕ) (t : Fin d → C), AlgebraicIndependent k t ∧
        ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range t)) (a j) := by sorry
