-- Prove2me | Theorems.hex_e8.hex_50.Thm_GlobalTheory_CompanionTheory_LogAlgPf_Lg_eq_truncEval
-- name    : GlobalTheory.CompanionTheory.LogAlgPf.Lg_eq_truncEval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:07.381348+00:00
-- url     : https://prove2.me/theorems/e850b7fa-b801-50c2-ae5f-7a6e2c8da476
-- title:
--   Log Alg Pf: Lg eq trunc Eval
-- statement:
--   The Log Alg Pf construction uses the Lg eq trunc Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L111-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L111-L133

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GlobalTheory.CompanionTheory.LogAlgPf.Lg_eq_truncEval {n : ℕ} (s : S) (hs : s ^ (n + 1) = 0) :
    truncEval s hs (PowerSeries.log ℚ) = large₂ n s := by sorry
