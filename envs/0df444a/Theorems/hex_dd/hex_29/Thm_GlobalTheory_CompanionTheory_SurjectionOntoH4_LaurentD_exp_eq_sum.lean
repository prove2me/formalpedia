-- Prove2me | Theorems.hex_dd.hex_29.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_LaurentD_exp_eq_sum
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD.exp_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:22.198752+00:00
-- url     : https://prove2.me/theorems/dd29ddf9-faf2-5351-a0c7-df2ced86dd1f
-- title:
--   Laurent D: exp eq sum
-- statement:
--   The Laurent D construction uses the exp eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonLNegMul.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonLNegMul.lean#L39-L41

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD.exp_eq_sum (g : Gam n d) : g = ∑ e, g e • (oneE e : Gam n d) := by sorry
