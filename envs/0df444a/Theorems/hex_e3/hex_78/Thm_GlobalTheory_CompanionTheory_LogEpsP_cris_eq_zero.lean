-- Prove2me | Theorems.hex_e3.hex_78.Thm_GlobalTheory_CompanionTheory_LogEpsP_cris_eq_zero
-- name    : GlobalTheory.CompanionTheory.LogEpsP.cris_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:41.725148+00:00
-- url     : https://prove2.me/theorems/e3788de6-e837-5114-af8d-cd3285da73f4
-- title:
--   Log Eps P: cris eq zero
-- statement:
--   The Log Eps P construction uses the cris eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L12-L16

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisZeroImageDividedPower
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogEpsP
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LogEpsP.cris_eq_zero (A : PAlg l) (n : ℕ) {y : Acris l}
    (hy : y ∈ Ideal.span {(l : Acris l)} ^ n) : A.cris n y = 0 := by sorry
