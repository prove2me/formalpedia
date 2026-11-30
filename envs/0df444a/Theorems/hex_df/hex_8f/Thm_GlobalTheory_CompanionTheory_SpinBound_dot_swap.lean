-- Prove2me | Theorems.hex_df.hex_8f.Thm_GlobalTheory_CompanionTheory_SpinBound_dot_swap
-- name    : GlobalTheory.CompanionTheory.SpinBound.dot_swap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:14:23.005607+00:00
-- url     : https://prove2.me/theorems/df8f4e46-d2dd-5d57-93c2-540f79e1d065
-- title:
--   Spin Bound: dot swap
-- statement:
--   The Spin Bound construction uses the dot swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L84-L100

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SpinBound.dot_swap (x g : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    dot (x ∘ Equiv.swap i j) g = dot x g + (x j - x i) * (g i - g j) := by sorry
