-- Prove2me | Theorems.hex_dc.hex_d0.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_add_p_pow_mul
-- name    : GroundTheory.PAdicHodge.ACris.exists_eq_add_p_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:10:05.306629+00:00
-- url     : https://prove2.me/theorems/dcd017af-bc98-5cd7-a1b0-a56d56ff4cd8
-- title:
--   ACris: exists eq add p pow mul
-- statement:
--   The ACris construction uses the exists eq add p pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L87-L102

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.exists_eq_add_p_pow_mul (k : ℕ) (y : ACris K p) :
    ∃ yk : ACrisZero K p, ∃ z : ACris K p,
      y = algebraMap (ACrisZero K p) (ACris K p) yk + (p : ACris K p) ^ k * z := by sorry
