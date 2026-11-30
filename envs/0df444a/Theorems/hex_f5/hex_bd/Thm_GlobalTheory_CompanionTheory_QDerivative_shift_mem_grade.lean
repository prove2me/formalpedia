-- Prove2me | Theorems.hex_f5.hex_bd.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_mem_grade
-- name    : GlobalTheory.CompanionTheory.QDerivative.shift_mem_grade
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:14.990623+00:00
-- url     : https://prove2.me/theorems/f5bdb830-4e52-5e73-a44f-7f8fe4aba6e9
-- title:
--   QDerivative: shift mem grade
-- statement:
--   The QDerivative construction uses the shift mem grade property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L182-L188

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

theorem GlobalTheory.CompanionTheory.QDerivative.shift_mem_grade (e : Module.Basis ℕ B M) (I : ℕ → Ideal B) (r : ℕ) (z : M)
    (hz : z ∈ grade e I r) : shift e z ∈ grade e I (r + 1) := by sorry
