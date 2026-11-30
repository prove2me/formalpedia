-- Prove2me | Theorems.hex_ea.hex_72.Thm_GlobalTheory_CompanionTheory_TorusChar_matrixExtendByZero_add
-- name    : GlobalTheory.CompanionTheory.TorusChar.matrixExtendByZero_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:15.981628+00:00
-- url     : https://prove2.me/theorems/ea7249eb-ddfa-5cc8-962b-0e5161ab70a4
-- title:
--   Torus Char: matrix Extend By Zero add
-- statement:
--   The Torus Char construction uses the matrix Extend By Zero add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L130-L131

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TorusChar.matrixExtendByZero_add {m : ℕ} (a b : Fin m → ℤ) (i : ℕ) : ext0 (a + b) i = ext0 a i + ext0 b i := by sorry
