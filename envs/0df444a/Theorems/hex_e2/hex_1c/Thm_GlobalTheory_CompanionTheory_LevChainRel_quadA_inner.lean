-- Prove2me | Theorems.hex_e2.hex_1c.Thm_GlobalTheory_CompanionTheory_LevChainRel_quadA_inner
-- name    : GlobalTheory.CompanionTheory.LevChainRel.quadA_inner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:06.752803+00:00
-- url     : https://prove2.me/theorems/e21ccf7d-1ac6-55e7-996f-dd4517354ba0
-- title:
--   Lev Chain Rel: quad A inner
-- statement:
--   The Lev Chain Rel construction uses the quad A inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L60-L69

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {L R : Type*} [Fintype L] [DecidableEq L] [Ring R] [Algebra ℂ R]

theorem GlobalTheory.CompanionTheory.LevChainRel.quadA_inner (u : L → L → R)
    (hu : ∀ k l k' l', u k l * u k' l' - u k' l' * u k l = (if l = k' then u k l' else 0) - (if l' = k then u k' l else 0))
    (N : L → L → ℂ) (k l : L) :
    u k l * quadA u N - quadA u N * u k l = (∑ l', N l' l • u k l') - ∑ k', N k k' • u k' l := by sorry
