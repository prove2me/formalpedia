-- Prove2me | Theorems.hex_fa.hex_be.Thm_GlobalTheory_NormalApprox_unitsIn_le
-- name    : GlobalTheory.NormalApprox.unitsIn_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:05:27.851867+00:00
-- url     : https://prove2.me/theorems/fabe1533-e4c1-4d97-81b7-8e10b92e4635
-- title:
--   Normal Approx: units In le
-- statement:
--   The Normal Approx construction uses the units In le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L195-L196

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]

theorem GlobalTheory.NormalApprox.unitsIn_le (S : Finset T) : unitsIn S ≤ nonZeroDivisors (norm S) := by sorry
