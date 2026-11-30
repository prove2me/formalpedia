-- Prove2me | Theorems.hex_e1.hex_68.Thm_GlobalTheory_MomOne_UW_charpoly_eq_of_isIso
-- name    : GlobalTheory.MomOne.UW.charpoly_eq_of_isIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:50:52.496369+00:00
-- url     : https://prove2.me/theorems/e1686280-4b6b-5da6-be0f-d16be88b43f9
-- title:
--   UW: charpoly eq of is Iso
-- statement:
--   The UW construction uses the charpoly eq of is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L38-L43

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)

theorem GlobalTheory.MomOne.UW.charpoly_eq_of_isIso (h : M.Ok) (z : ℂ) : ℘[M.L] z =
    M.c ^ 2 * (M.x z + (M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) / 12) := by sorry
