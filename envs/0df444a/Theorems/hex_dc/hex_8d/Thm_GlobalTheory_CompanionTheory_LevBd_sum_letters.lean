-- Prove2me | Theorems.hex_dc.hex_8d.Thm_GlobalTheory_CompanionTheory_LevBd_sum_letters
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_letters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:33.341094+00:00
-- url     : https://prove2.me/theorems/dc8d1aee-34a9-5117-ad7b-4d9d73937d8e
-- title:
--   Lev Bd: sum letters
-- statement:
--   The Lev Bd construction uses the sum letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L201-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L201-L213

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LevBd.sum_letters {M : Type*} [AddCommMonoid M] (lev : Fin n → ℕ) [∀ l : Lt n, Decidable (inUU lev l)]
    (f : Lt n → M) :
    (∑ l : Lt n, if inUU lev l then f l else 0) =
      ∑ s, ∑ a, ∑ b, if h : Sx lev a b then f (s, ⟨(a, b), h.1⟩) else 0 := by sorry
