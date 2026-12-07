-- Prove2me | Theorems.hex_f8.hex_12.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_norm_le_col_left
-- name    : GlobalTheory.CompanionTheory.ParsC.Theta.norm_le_col_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:44.770974+00:00
-- url     : https://prove2.me/theorems/f81296c9-e896-58d7-9d7a-1d9a3032bd78
-- title:
--   Theta: norm le col left
-- statement:
--   The Theta construction uses the norm le col left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L31-L37

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta

theorem GlobalTheory.CompanionTheory.ParsC.Theta.norm_le_col_left (κ : M22) (y : V2) : ‖κ‖ ≤ ‖col κ y‖ := by sorry
