-- Prove2me | Theorems.hex_e0.hex_74.Thm_GroundTheory_PAdicHodge_WittLift_red_p_smul
-- name    : GroundTheory.PAdicHodge.WittLift.red_p_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:40.77867+00:00
-- url     : https://prove2.me/theorems/e07409ef-63ea-5ffc-83a9-fa6f39a15812
-- title:
--   Witt Lift: red p smul
-- statement:
--   The Witt Lift construction uses the red p smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L173-L175

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}
omit [Fintype ι]

theorem GroundTheory.PAdicHodge.WittLift.red_p_smul (x : ι → 𝕎 k) : red ((p : 𝕎 k) • x) = 0 := by sorry
