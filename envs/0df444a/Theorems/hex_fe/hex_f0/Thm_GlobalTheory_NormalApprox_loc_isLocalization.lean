-- Prove2me | Theorems.hex_fe.hex_f0.Thm_GlobalTheory_NormalApprox_loc_isLocalization
-- name    : GlobalTheory.NormalApprox.loc_isLocalization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:58:10.581659+00:00
-- url     : https://prove2.me/theorems/fef073ee-73d8-4c05-a927-a4b397078672
-- title:
--   Normal Approx: loc is Localization
-- statement:
--   The Normal Approx construction uses the loc is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L200-L207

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

theorem GlobalTheory.NormalApprox.loc_isLocalization (S : Finset T) : IsLocalization (unitsIn S) (loc S) := by sorry
