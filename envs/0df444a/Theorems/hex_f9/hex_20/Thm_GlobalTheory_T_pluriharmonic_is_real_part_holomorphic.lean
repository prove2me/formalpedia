-- Prove2me | Theorems.hex_f9.hex_20.Thm_GlobalTheory_T_pluriharmonic_is_real_part_holomorphic
-- name    : GlobalTheory.T.pluriharmonic_is_real_part_holomorphic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:34:13.545904+00:00
-- url     : https://prove2.me/theorems/f920f07f-6715-4203-af33-fccff515406c
-- title:
--   T: pluriharmonic is real part holomorphic
-- statement:
--   The T construction uses the pluriharmonic is real part holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicIsRealPartHolomorphicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicIsRealPartHolomorphicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphic
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pluriharmonic_is_real_part_holomorphic : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set (Pt E g)} (u : Pt E g → ℝ), IsOpen U → SimplyConnectedSpace U → ContDiffOn ℝ ∞ u U → (∀ P ∈ U, ∀ v w : Pt E g, ddc u P v w = 0) → ∃ F : Pt E g → ℂ, DifferentiableOn ℂ F U ∧ ∀ P ∈ U, (F P).re = u P := by sorry
