-- Prove2me | Theorems.hex_ed.hex_75.Thm_GlobalTheory_CompanionTheory_QDerivative_nilpotent_of_pow_mem
-- name    : GlobalTheory.CompanionTheory.QDerivative.nilpotent_of_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:11.385397+00:00
-- url     : https://prove2.me/theorems/ed75c716-abb3-55ad-8327-455acd8b8711
-- title:
--   QDerivative: nilpotent of pow mem
-- statement:
--   The QDerivative construction uses the nilpotent of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConnectionOnDividedPowerBasis.lean#L93-L115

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

theorem GlobalTheory.CompanionTheory.QDerivative.nilpotent_of_pow_mem (J : Ideal B) (hJ : IsNilpotent J) (A : Module.End B M)
    (h : ∀ z, A z ∈ J • (⊤ : Submodule B M)) : IsNilpotent A := by sorry
