-- Prove2me | Theorems.hex_e9.hex_58.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_Bd_sum
-- name    : GlobalTheory.CompanionTheory.RealCountG.DomA.Bd.sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:05:17.80742+00:00
-- url     : https://prove2.me/theorems/e958bad8-27f3-5150-b633-4f6a6dfe033f
-- title:
--   Bd: sum
-- statement:
--   The Bd construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeff.lean#L114-L119

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.DomA
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.DomA.Bd.sum {ι : Type*} {φ : (Fin n → ℤ) →+ ℤ} (s : Finset ι) (F : ι → LP n) {B : ℤ}
    (h : ∀ i ∈ s, Bd φ (F i) B) : Bd φ (∑ i ∈ s, F i) B := by sorry
