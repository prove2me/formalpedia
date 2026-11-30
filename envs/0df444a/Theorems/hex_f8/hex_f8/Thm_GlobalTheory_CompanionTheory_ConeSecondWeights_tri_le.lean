-- Prove2me | Theorems.hex_f8.hex_f8.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_tri_le
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.tri_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:17.553467+00:00
-- url     : https://prove2.me/theorems/f8f83c0c-d65e-5536-9089-565271156881
-- title:
--   Cone Second Weights: tri le
-- statement:
--   The Cone Second Weights construction uses the tri le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L30-L53

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.tri_le (e : Fin n → Fin n → ℝ) (h0 : ∀ a, e a a = 0) (ha : ∀ a b, e b a = - e a b)
    (hs : ∀ a b, a ≠ b → e a b = 1 ∨ e a b = -1) (a b c : Fin n) : tri e a b c ≤ triT a b c := by sorry
