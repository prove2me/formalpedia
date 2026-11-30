-- Prove2me | Theorems.hex_fd.hex_95.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_lt_of_lev
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.lt_of_lev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:13.766997+00:00
-- url     : https://prove2.me/theorems/fd9531ff-0110-5dad-98b2-31d122f4dc87
-- title:
--   Cone Second Weights: lt of lev
-- statement:
--   The Cone Second Weights construction uses the lt of lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L198-L201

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.lt_of_lev {lam : Fin n → ℤ} {lev : Fin n → ℕ} (hlev : IsLev lam lev) {a b : Fin n}
    (h : lev a < lev b) : a < b := by sorry
