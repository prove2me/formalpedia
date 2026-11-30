-- Prove2me | Theorems.hex_ea.hex_c6.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_blocks
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.blocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:30.413866+00:00
-- url     : https://prove2.me/theorems/eac6befb-ed46-5293-9d8b-3513af08f85c
-- title:
--   Lemma HG: blocks
-- statement:
--   The Lemma HG construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L482-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L482-L546

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.blocks (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (H : ∀ i, i + 1 < n → f i < f (i + 1) ∨ f (i + 1) + 1 = f i) (b : ℕ) (hb : b < n) :
    ∃ p q, p ≤ b ∧ b < q ∧ q ≤ n ∧ (∀ c, c < n → (c < p ↔ f c + c < f b + b)) ∧
      (∀ c, c < n → (c < q ↔ f c + c ≤ f b + b)) ∧ f b + b + 1 = p + q := by sorry
