-- Prove2me | Theorems.hex_f4.hex_1e.Thm_GlobalTheory_CompanionTheory_ClassBij_conjE_conjE
-- name    : GlobalTheory.CompanionTheory.ClassBij.conjE_conjE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:35:32.84002+00:00
-- url     : https://prove2.me/theorems/f41e51a8-533d-52ea-89b8-8907e64c5807
-- title:
--   Class Bij: conj E conj E
-- statement:
--   The Class Bij construction uses the conj E conj E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L14-L15

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjugateEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj TwConjugate)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClassBij
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ClassBij.conjE_conjE (x : E) : conjE E (conjE E x) = x := by sorry
