-- Prove2me | Theorems.hex_e1.hex_1e.Thm_GlobalTheory_HatNF_WordL_word_l_shape
-- name    : GlobalTheory.HatNF.WordL.word_l_shape
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:05:10.206881+00:00
-- url     : https://prove2.me/theorems/e11e67fd-5359-4051-904e-7b3edfc86548
-- title:
--   Word L: word l shape
-- statement:
--   The Word L construction uses the word l shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L91-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L91-L147

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWordStatement
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.WordL

theorem GlobalTheory.HatNF.WordL.word_l_shape : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ (L : LevelData A P.r) (st : Start A) (s : ℂ), Comparison₂ d L st s → ∀ (S : Type) [Fintype S] [DecidableEq S], ∀ w : List (Letter ℂ S), admitted st w → ∀ Y ∈ (ofWord L st w).inv, Y + 1 ∈ (ofWord L st w).inv → ∃ E : SlopeTestRemainingChoices S A, (∀ e e', E e e' ∈ nfSpan d ∅ 0 0 0) ∧ (ofWord L st w).l L Y = io (d.L.l0 Y) + kapL d.L * E := by sorry
