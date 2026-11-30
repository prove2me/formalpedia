-- Prove2me | Theorems.hex_e5.hex_a9.Thm_GlobalTheory_CompanionTheory_EtaleLift_isNilpotent_ker_toBase
-- name    : GlobalTheory.CompanionTheory.EtaleLift.isNilpotent_ker_toBase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:19.208962+00:00
-- url     : https://prove2.me/theorems/e5a98667-fd6e-59b3-b7ab-0880a1019dab
-- title:
--   Etale Lift: is Nilpotent ker to Base
-- statement:
--   The Etale Lift construction uses the is Nilpotent ker to Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueLiftOfNilpotent.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueLiftOfNilpotent.lean#L38-L43

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
variable {B : Type} [CommRing B] (J : Ideal B)

theorem GlobalTheory.CompanionTheory.EtaleLift.isNilpotent_ker_toBase (n : ℕ) : IsNilpotent (RingHom.ker (toBase J n)) := by sorry
