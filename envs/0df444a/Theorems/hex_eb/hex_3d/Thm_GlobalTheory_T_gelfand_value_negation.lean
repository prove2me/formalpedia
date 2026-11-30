-- Prove2me | Theorems.hex_eb.hex_3d.Thm_GlobalTheory_T_gelfand_value_negation
-- name    : GlobalTheory.T.gelfand_value_negation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:34:15.582227+00:00
-- url     : https://prove2.me/theorems/eb3d05d9-fca3-5600-a52e-bb5b6ca51be4
-- title:
--   T: gelfand value negation
-- statement:
--   The T construction uses the gelfand value negation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValueNegationStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValueNegationStatement.lean#L12-L13

import Mathlib
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegation
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gelfand_value_negation : ∀ (n : ℕ) (cc : Fin n → ℂ) (m : ℕ), (-1 : ℂ) ^ m * GlobalTheory.Dec.gelfVal (fun a => - cc a) m = phiSeq (n : ℂ) (GlobalTheory.Dec.gelfVal cc) m := by sorry
